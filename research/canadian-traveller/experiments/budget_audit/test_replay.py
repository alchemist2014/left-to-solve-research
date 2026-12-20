"""Exercise the budget verifier on 61 sites with nonempty and empty digests."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def case(binary,root):
    count = 61
    road = root/"tiny.txt"
    with road.open("w") as f:
        print(count,count+1,count,count,count+1,file=f)
        for i in range(count):
            print(i,i,i,file=f)
        for i in range(count):
            print(i,(i+1)%count,1,1,1,0,i,0,file=f)
        print(0,60,121,1,1,0,61,0,file=f)
    rows = []
    empty = sha256(b"").hexdigest()
    paid = sha256(" ".join(map(str,range(1,60))).encode("ascii")).hexdigest()
    for s in range(60):
        d = 60-s
        rows.append(f"{s} 60 {d} {d if s else 0} 1")
        rows.append(f"{0 if s else 59} {d} {empty if s else paid} {d} "+
                    " ".join(map(str,range(s,60))))
    payload = "\n".join(rows)+"\n"
    for i,trial in enumerate((payload,payload.replace(paid,"a"*64),
                              payload.replace("59 60 "+paid,"58 60 "+paid),
                              payload+"1",payload.replace(" 60 0 1\n"," 60 1 1\n",1),
                              payload.replace(" 60 0 1 2 "," 60 1 0 2 ",1))):
        result = subprocess.run([binary,road,"60"],text=True,input=trial,
                                capture_output=True)
        if (result.returncode==0)!=(i==0) or (i==0 and result.stdout.strip()!="60 60 59"):
            raise AssertionError((i,result.returncode,result.stdout,result.stderr))
    print("PASS 6 verifier cases")


if __name__=="__main__":
    with TemporaryDirectory() as tmp:
        case(Path(sys.argv[1]).resolve(),Path(tmp))
