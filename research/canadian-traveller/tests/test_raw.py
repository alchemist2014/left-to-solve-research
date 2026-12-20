"""Original links are frozen before any report is loaded."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from experiments.raw import freeze, project_raw, link_archive


class Raw(unittest.TestCase):
    def setUp(self):
        self.g = SimpleNamespace(osm=[19,22,17], u=[0,0,1], v=[1,1,2], cm=[25,26,30],
                                 forward=[1,0,1], reverse=[0,1,1],
                                 way=[980,981,981], part=[0,0,1])
        self.nodes = [{"id":"0","osm":"17"},{"id":"2","osm":"19"}]
        self.matches = [{"edge":"4","way":"981","part":"0"},
                        {"edge":"2","way":"981","part":"1"}]

    def test_order_and_relocation(self):
        with TemporaryDirectory() as d:
            p = Path(d)/"g"
            a=freeze(self.g,p)
            self.assertEqual(p.read_text(),"3 3\n0 1 25 1 0\n0 1 26 0 1\n1 2 30 1 1\n")
            sites, edges = project_raw(self.g,self.nodes,[0,2],self.matches)
            self.assertEqual(sites,{0:2,2:0})
            self.assertEqual(edges,{4:1,2:2})
            self.assertEqual(project_raw(self.g,self.nodes,[0,2],self.matches[::-1])[1],edges)
            self.assertEqual(a,freeze(self.g,p))
            self.assertEqual(project_raw(self.g,self.nodes,[0,2],[])[1],{})
            self.assertEqual(a,freeze(self.g,p))
            moved=[{"edge":"9","way":"980","part":"0"}]
            self.assertEqual(project_raw(self.g,self.nodes,[0,2],moved)[1],{9:0})
            self.assertEqual(a,freeze(self.g,p))
            g=link_archive(p)
            self.assertEqual(g.n,3)
            self.assertEqual(g.step(0,0), (1,25))
            self.assertEqual(g.step(1,1), (0,26))
            self.assertEqual(g.step(2,2), (1,30))
            with self.assertRaises(ValueError):
                g.step(0,1)

    def test_bad_map(self):
        with self.assertRaises(ValueError):
            project_raw(self.g,self.nodes,[0,2],self.matches+[{"edge":"4","way":"980","part":"0"}])
        with self.assertRaises(ValueError):
            project_raw(self.g,self.nodes,[0,2],[{"edge":"7","way":"990","part":"0"}])
