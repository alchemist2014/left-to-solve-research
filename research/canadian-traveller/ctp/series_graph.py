"""Recognition and deterministic distance queries on undirected TTSP expressions."""

from collections import deque
from typing import NamedTuple


class Piece(NamedTuple):
    """An edge ID for E, or earlier row IDs in travel order for S or P."""

    kind: str
    start: int
    end: int
    items: tuple


def _terminals(graph, s, t):
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if s == t:
        raise ValueError('distinct terminals required')


def validate(graph, s, t, rows):
    """Verify the entire expression, not only its port distances.

    Unique internal series joins preclude hidden contacts between branches.
    Unused isolated vertices play no role.
    """
    _terminals(graph, s, t)
    used = set()
    joins = {s, t}
    claimed = set()
    table = []
    if not isinstance(rows, (list, tuple)):
        raise ValueError('expected a table of pieces')
    for index, row in enumerate(rows):
        if not isinstance(row, (tuple, list)) or len(row) != 4:
            raise ValueError('invalid expression row')
        op, u, v, items = row
        graph.validate_vertex(u)
        graph.validate_vertex(v)
        if u == v or op not in ('S', 'P', 'E') or not isinstance(items, (tuple, list)):
            raise ValueError('invalid piece or ports')
        items = tuple(items)
        if op == 'E':
            if len(items) != 1:
                raise ValueError('one physical ID required')
            (edge,) = items
            if graph.other(edge, u) != v or edge in used:
                raise ValueError('wrong endpoint or repeated physical edge')
            used.add(edge)
        else:
            if len(items) < 2:
                raise ValueError('not a composition')
            port = u
            for j, child in enumerate(items):
                if type(child) is not int or not 0 <= child < index or child in claimed:
                    raise ValueError('invalid expression tree')
                claimed.add(child)
                part = table[child]
                if part.start != port:
                    raise ValueError('entry ports disagree')
                if op == 'P' or j == len(items) - 1:
                    if part.end != v:
                        raise ValueError('exit ports disagree')
                else:
                    port = part.end
                    if port in joins:
                        raise ValueError('reused internal vertex')
                    joins.add(port)
        table.append(Piece(op, u, v, items))
    if (
        not table
        or len(claimed) != len(table) - 1
        or table[-1][1:3] != (s, t)
        or len(used) != len(graph.edges)
    ):
        raise ValueError('incomplete or incorrectly rooted expression')
    return tuple(table)


def decompose(graph, s, t):
    """Reduce a two-terminal series-parallel graph and orient from s to t.

    Merge parallel links immediately. A queue holds candidate degree-two
    vertices. No traversal here or in the policy uses the Python call stack
    to represent nested graph pieces.
    """
    _terminals(graph, s, t)
    parts = []
    adj = [dict() for _ in range(graph.n)]
    pending = deque()

    def add(piece):
        _, u, v, _ = piece
        if u == v:
            raise ValueError('loops are outside the TTSP model')
        i = len(parts)
        parts.append(piece)
        if v in adj[u]:
            parts.append(Piece('P', u, v, (adj[u][v], i)))
            i += 1
        adj[u][v] = adj[v][u] = i
        for x in (u, v):
            if x != s and x != t and len(adj[x]) == 2:
                pending.append(x)

    for edge, (u, v, _) in enumerate(graph.edges):
        add(Piece('E', u, v, (edge,)))
    while pending:
        x = pending.popleft()
        if len(adj[x]) != 2:
            continue
        u, v = sorted(adj[x])
        adj[x].clear()
        add(Piece('S', u, v, (adj[u].pop(x), adj[v].pop(x))))
    if t not in adj[s] or sum(map(len, adj)) != 2:
        raise ValueError('no series-parallel reduction with the given terminals')

    stack = [(adj[s][t], s, t)]
    while stack:
        i, u, v = stack.pop()
        op, start, _, ids = parts[i]
        if op == 'P':
            stack.extend((z, u, v) for z in ids)
        elif op == 'S':
            if u != start:
                ids = ids[::-1]
            child = parts[ids[0]]
            mid = child.start if child.end == u else child.end
            stack.extend(((ids[0], u, mid), (ids[1], mid, v)))
        parts[i] = Piece(op, u, v, ids)
    return validate(graph, s, t, parts)


class Prices:
    """Maintain optimistic distances by deleting one newly blocked edge."""

    def __init__(self, graph, table):
        self.table = table
        self.root = len(table) - 1
        self.dead = 1 + sum(w for _, _, w in graph.edges)
        self.leaf = [None] * len(graph.edges)
        self.parent = [None] * len(table)
        self.cost = []
        for i, (op, _, _, ids) in enumerate(table):
            if op == 'E':
                self.leaf[ids[0]] = i
                self.cost.append(graph.edges[ids[0]][2])
            else:
                for j in ids:
                    self.parent[j] = i
                self.cost.append(self._value(i))

    def _value(self, i):
        node = self.table[i]
        if node.kind == 'S':
            return min(self.dead, sum(self.cost[j] for j in node.items))
        return min(self.cost[j] for j in node.items)

    def delete(self, edge):
        i = self.leaf[edge]
        self.cost[i] = self.dead
        i = self.parent[i]
        while i is not None:
            new = self._value(i)
            if self.cost[i] == new:
                break
            self.cost[i] = new
            i = self.parent[i]

    def path(self, root):
        """Iterate the chosen route. Stop on the first failed attempt."""
        stack = [root]
        while stack:
            op, _, _, ids = self.table[stack.pop()]
            if op == 'E':
                yield ids[0]
            elif op == 'P':
                stack.append(min(ids, key=self.cost.__getitem__))
            else:
                stack.extend(reversed(ids))
