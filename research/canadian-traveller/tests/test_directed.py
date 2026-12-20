import unittest
from ctp.graph import Graph
from experiments.directed import route, reverse_tree, attempt, validate


class Directed(unittest.TestCase):
    def test_complete_target_and_current_optima(self):
        from experiments.directed import target_records
        cases = {"clear":set(),"storm":{1}}
        sites = [0,1,2]
        ideals = {"clear":[2,1,0],"storm":[4,None,0]}
        rows = [dict(case=name,s=str(s),t="2",blocks=str(len(group)),
                     directed=str(ideals[name][s] or ""))
                for name,group in cases.items() for s in (0,1)]
        def read(data):
            return list(target_records(data,2,sites,cases,ideals))
        self.assertEqual(read(rows),[("clear",0,2),("clear",1,1),
                                     ("storm",0,4),("storm",1,None)])
        for bad in (rows[:2],rows[:-1]+[rows[0]],rows+rows[:1]):
            with self.assertRaises(ValueError):
                read(bad)
        for change in (dict(s="2"),dict(t="1"),dict(s="4"),dict(case="other"),
                       dict(blocks="1"),dict(directed="3"),dict(directed="")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                read([{**rows[0],**change}]+rows[1:])
        with self.assertRaises(ValueError):
            read(rows[:-1]+[dict(rows[-1],directed="1")])

    def test_trap(self):
        g = Graph(3,[(0,1,1),(1,2,1),(0,2,4)])
        f = [(1,0),(1,1),(1,1)]
        for observe in (True, False):
            result = attempt(g,f,0,2,{1},observe)
            self.assertIsNone(result[0])
            self.assertEqual(result[1],[0])
            self.assertEqual(result[2],{1})
            self.assertEqual(validate(g,f,0,2,{1},[0],False),1)

    def test_early_disclosure(self):
        g = Graph(4,[(0,1,1),(1,2,1),(2,3,1),(0,3,4)])
        f = [(1,1)]*4
        for observe in (True,False):
            cost,path,bad = attempt(g,f,0,3,{2},observe)
            self.assertEqual(cost,8)
            self.assertEqual(path,[0,1,1,0,3])
            self.assertEqual(bad,{2})
            self.assertEqual(cost,validate(g,f,0,3,{2},path,True))
        self.assertEqual(attempt(g,f,0,3,{1,2},True)[2], {1})
        self.assertEqual(attempt(g,f,0,3,{0,1,3},True)[2], {0,3})

    def test_parallel_and_opposite(self):
        g = Graph(3,[(0,1,1),(0,1,5),(1,2,6)])
        f = [(0,1),(1,0),(1,1)]
        d,parent = reverse_tree(g,f,2,set())
        self.assertEqual(d[0],11)
        self.assertEqual(list(route(g,parent,0,2)),[1,2])
        self.assertEqual(attempt(g,f,2,0,set(),True)[0],7)
        with self.assertRaises(ValueError):
            validate(g,f,0,2,set(),[0,2],True)


if __name__ == '__main__':
    unittest.main()
