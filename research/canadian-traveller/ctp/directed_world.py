"""Directed test world with separate endpoint observations and remote queries."""


class Trip:
    def __init__(self, net, s, failed):
        net.graph.validate_vertex(s)
        failed = tuple(failed)
        for e in failed:
            net.graph.validate_edge(e)
        self.net, self.pos, self.failed = net, s, frozenset(failed)
        self.cost, self.steps, self.checks, self.seen = 0, [], [], set()

    def local(self):
        ids = {e for _,_,e in self.net.graph.adj[self.pos]}
        self.seen.update(ids)
        return self.failed & ids

    def step(self, e):
        if e not in self.seen or e in self.failed:
            raise AssertionError("unknown or failed step")
        v = self.net.graph.other(e, self.pos)
        if not any(edge == e for _,_,edge in self.net.out[self.pos]):
            raise AssertionError("against direction")
        self.steps.append(e)
        self.pos = v
        self.cost += self.net.graph.edges[e][2]

    def check(self, e):
        self.net.graph.validate_edge(e)
        if e in self.seen or self.pos in self.net.graph.edges[e][:2]:
            raise AssertionError("wasted check")
        self.checks.append((self.pos,e))
        self.seen.add(e)
        return e not in self.failed
