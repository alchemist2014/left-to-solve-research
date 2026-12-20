"""The paper table must use the verified summaries."""
import json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from experiments import directed_table as paper
from experiments.advance import ARMS, LENGTH


class Table(unittest.TestCase):
    def test_bind_all_summaries(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            (root/"results").mkdir()
            with patch.object(paper,"ROOT",root):
                for kind in ("advance","original","length","original-length"):
                    with self.subTest(kind):
                        path=root/"results"/(kind+".json")
                        manifest=(root/"local"/kind/"manifest.json" if kind.startswith("original")
                                  else root/"local"/(kind+"-manifest.json"))
                        manifest.parent.mkdir(exist_ok=True,parents=True)
                        labels=list(LENGTH if "length" in kind else ARMS)
                        view="original" if kind.startswith("original") else "compressed"
                        arms={key:{"stranded":129} for key in labels}
                        path.write_text(json.dumps({"pool50":{"arms":arms}}))
                        info={"summary":sha256(path.read_bytes()).hexdigest(),"view":view,"arms":labels}
                        if view=="original":
                            key="length" if "length" in kind else "advance"
                            ref=root/"local"/(key+"-manifest.json")
                            info["reference_manifest"]=sha256(ref.read_bytes()).hexdigest()
                            manifest.write_text(json.dumps({**info,"reference_manifest":"0"*64}))
                            with self.assertRaisesRegex(ValueError,"reference"):
                                paper.load(kind)
                        for k,bad in (("view","compressed" if view=="original" else "original"),
                                      ("arms",labels[:-1])):
                            manifest.write_text(json.dumps({**info,k:bad}))
                            with self.assertRaisesRegex(ValueError,k):
                                paper.load(kind)
                        manifest.write_text(json.dumps(info))
                        self.assertEqual(paper.load(kind),arms)
                        path.write_text(path.read_text().replace("129","99999"))
                        with self.assertRaisesRegex(ValueError,"summary"):
                            paper.load(kind)
                        del arms[labels[-1]]
                        path.write_text(json.dumps({"pool50":{"arms":arms}}))
                        manifest.write_text(json.dumps({**info,"summary":sha256(path.read_bytes()).hexdigest()}))
                        with self.assertRaisesRegex(ValueError,"arms"):
                            paper.load(kind)
