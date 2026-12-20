"""Independent, offline physical audit for the history policy.

The verifier sees all outcomes to enumerate the potential tests before
the shift. It also models actual physical motion. Every direct failure
checks the corresponding list entry. There is no import from the policy.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import inf, ceil

from ..series_audit.reference import Context, Audit


def initial(owner):
    return min(sum(link.born for link in seq) for seq in owner.routes.values())


class Persistent:
    # Use the independent flat endpoint walk, not the online movement code.
    travel = Audit.travel
    physical = Audit.physical
    rewind = Audit.rewind

    def __init__(self, expr, rng, cfg):
        self.expr = expr
        self.rng = rng
        self.w = expr.w
        self.D, path = expr.checked(expr.w.hidden)
        self.optimal = set(path)
        self.slots = {}
        self.mode = 0
        self.Q = cfg.quota
        self.N = cfg.tiers
        self.B = cfg.n
        self.eta = F(1, self.N)
        self.coeff = F(1, 4 * cfg.scale)
        self.M = 1 << cfg.bits
        self.grid = 1 << cfg.grid_bits
        self.rate = cfg.scale**2 * cfg.n**3
        self.a = cfg.rate
        self.v = expr.s
        self.stack = []
        self.total = self.local = 0
        self.failures = set()
        self.count = Counter()
        self.history = []
        self.choices = []
        self.records = []
        self.orders = []
        self.m = 0  # Makes every positive direct failure count during list enumeration.
        self.root = Context(self, set(), None, 0, expr=expr)
        self.m = expr.shortest(set())[0]
        self.owners = []
        self.parents = {}
        self.saturated = []
        self.visit_tree(self.root)
        self.previously = set()
        if not (set(self.slots) <= self.w.hidden):
            raise AssertionError("set(self.slots)<=self.w.hidden")
        if not (len(self.saturated) * self.Q <= len(self.slots)):
            raise AssertionError("len(self.saturated)*self.Q<=len(self.slots)")
        if not (len(self.owners) <= 1 + 2 * len(self.saturated)):
            raise AssertionError("len(self.owners)<=1+2*len(self.saturated)")
        self.count["potential slots"] = len(self.slots)
        self.count["critical searches"] = sum(C.critical for C in self.owners)

    def visit_tree(self, C):
        if C.shape is None:
            return
        self.owners.append(C)
        if C.critical:
            C.static_m = initial(C)
        C.children = []
        C.satpref = None
        C.exposed = set()
        for link in C.assigned:
            if link.macro is None:
                continue
            self.saturated.append(link)
            for opt in link.options:
                seq = C.routes[opt]
                C.exposed.update(a for a in seq[seq.index(link) + 1 :] if a.owner is C)
            if link.inner and link.inner.critical:
                if C.satpref is not None:
                    raise AssertionError("C.satpref is None")
                C.satpref = link
            for E in [link.macro, link.inner]:
                if E is None:
                    continue
                C.children.append(E)
                self.parents[E] = link
                self.visit_tree(E)
        if C.critical:
            C.critical_children = [E for E in C.children if E.critical]
            C.static_t = C.D - sum(E.D - E.static_m for E in C.critical_children)

    def update_residual(self, C):
        if not C.critical:
            return 0
        merged = C.residual | self.w.known

        def initprice(seq):
            return sum(link.expr.shortest(merged)[0] for link in seq)

        C.base_opt = min(C.routes, key=lambda r: initprice(C.routes[r]))
        C.m = initprice(C.routes[C.base_opt])
        if C in self.parents and self.parents[C].count < self.Q:
            if not (C.m == C.static_m):
                raise AssertionError("C.m==C.static_m")
        if C.m > C.static_m:
            self.count["changed critical start"] += 1
        child_error = sum(self.update_residual(E) for E in C.critical_children)
        C.t = C.D - sum(E.D - E.m for E in C.critical_children)
        C.earlier = C.satpref.inner.base_opt if C.satpref else C.wit
        if not (C.m <= C.t <= C.D):
            raise AssertionError("C.m<=C.t<=C.D")
        if not (C.t - C.m + child_error == C.D - C.m):
            raise AssertionError("C.t-C.m+child_error==C.D-C.m")
        if C.t > C.static_t:
            self.count["residual raised t"] += 1
        return C.D - C.m

    def active(self, link):
        return link.count >= self.Q

    def direct(self, link):
        g, path = link.expr.shortest(self.w.known)
        if not (g < inf):
            raise AssertionError("g<inf")
        f = self.physical(path)
        if f is None:
            if not (g == link.true[0]):
                raise AssertionError("g==link.true[0]")
            return g, None
        d = link.cost() - g
        if not (self.slots[f] == (link, link.count, g, d)):
            raise AssertionError("self.slots[f]==(link,link.count,g,d)")
        link.count += 1
        self.count["direct failures"] += 1
        if self.active(link):
            self.count["activations"] += 1
            if not (link.macro is not None):
                raise AssertionError("link.macro is not None")
        return g, d

    def operate(self, link):
        if not (link not in self.used and self.active(link)):
            raise AssertionError("link not in self.used and self.active(link)")
        self.used.add(link)
        self.count["active calls"] += 1
        if link in self.previously:
            self.count["repeated active calls"] += 1
        self.previously.add(link)
        if not self.search(link.macro):
            return False
        if link.kind == "head":
            self.count["inner calls"] += 1
            return self.search(link.inner)
        return True

    def pass_through(self, C, P, suffix):
        if self.cover and C.critical:
            if not (self.pos[C][C.wit] >= min(self.pos[C][opt] for opt in P.options)):
                raise AssertionError(
                    "self.pos[C][C.wit]>=min(self.pos[C][opt] for opt in P.options)"
                )
        if not self.operate(P):
            return False
        s = 0
        for j, A in enumerate(suffix):
            if not (A.owner is C and A.kind == "tail" and A in C.exposed):
                raise AssertionError(
                    "A.owner is C and A.kind=='tail' and A in C.exposed"
                )
            while not self.active(A):
                if A.cost() > self.T:
                    return False
                g, delta = self.direct(A)
                if delta is None:
                    s += g
                    if s > self.T:
                        return j + 1 == len(suffix)
                    break
                self.count["pass failures"] += 1
                if C.critical and self.cover:
                    if not (
                        self.pos[C][C.wit] >= min(self.pos[C][opt] for opt in A.options)
                    ):
                        raise AssertionError(
                            "self.pos[C][C.wit]>=min(self.pos[C][opt] for opt in A.options)"
                        )
                r, _ = C.best[A]
                if r + g > self.G:
                    self.count["pass deficit"] += 1
            if self.active(A):
                if not self.operate(A):
                    return False
                s = 0
        return True

    def departure_data(self):
        t = 1 + len(self.Y)
        j = 1 << (t.bit_length() - 1)
        H = self.T if j == 1 else sum(self.Y[j // 2 - 1 : j - 1], F()) / (j // 2)
        if not (0 <= H <= self.T):
            raise AssertionError("0<=H<=self.T")
        self.blocks[j] = H
        self.upper(H)

        b = min(F(1), F(self.rate, j))
        self.history.append((j, H, b))
        if b < 1:
            self.count["rate below one"] += 1
        return j, H, b

    def upper(self, H):
        upper = sum(max(0, C.t - max(C.m, H)) for C in self.owners if C.critical)
        if not (upper <= max(0, self.D - H)):
            raise AssertionError("joint interval length above the common mean")

    def search(self, C):
        if not (C not in self.called):
            raise AssertionError("C not in self.called")
        self.called.add(C)
        if C.shape is None:
            if not (not C.critical):
                raise AssertionError("not C.critical")
            return False
        if C.expr is not None and C.expr.checked(self.w.known)[0] > self.T:
            self.count["unavailable"] += 1
            return False
        if not (self.v == C.s):
            raise AssertionError("self.v==C.s")
        base = len(self.stack)
        order = C.shape.order(self.rng)
        self.orders.append(tuple(order))
        pos = {opt: i for i, opt in enumerate(order)}
        self.pos[C] = pos
        marks = defaultdict(list)
        activation = {
            min(pos[opt] for opt in A.options): A for A in C.assigned if self.active(A)
        }
        strong_price = None
        tail_price = {}

        def price(opt):
            return sum(link.cost() for link in C.routes[opt])

        while True:
            old = len(self.w.known)
            costs = {opt: price(opt) for opt in order}
            start = next(
                (i for i, opt in enumerate(order) if costs[opt] <= self.T), None
            )
            if start is None:
                if not (not (C.critical and self.cover)):
                    raise AssertionError("not (C.critical and self.cover)")
                return False
            j, H, b = self.departure_data()
            q = inf
            end = len(order)
            for i in range(start, len(order)):
                if i > start:
                    thresh = max(F(1, self.B), 1 - q / self.T)
                    if i in activation or any(v <= thresh for v in marks[i]):
                        end = i
                        break
                    if marks[i]:
                        self.count["skipped mark"] += 1
                q = min(q, costs[order[i]])
            if strong_price is not None:
                if not (q > strong_price):
                    raise AssertionError("q>strong_price")
            if end in tail_price:
                if not (q > tail_price[end]):
                    raise AssertionError("q>tail_price[end]")
            J = self.eta * self.T + self.coeff * max(0, H - q) ** 2 / self.T
            chosen = next(
                opt for opt in order[start:end] if costs[opt] <= min(q + J, self.T)
            )
            w = costs[chosen]
            self.choices.append((pos[chosen], q, w, end))
            prior_records = len(self.Y)
            self.count["departures"] += 1
            h = 1 - w / self.T + self.eta
            links = C.routes[chosen]
            frozen = {link: link.cost() for link in links}
            x = F(0)
            u = F(0)
            ordinary = F(0)
            tail = F(0)
            entered = False
            leave = False
            for pidx, link in enumerate(links):
                if link.owner is not C:
                    raise AssertionError("link.owner is C")
                if self.active(link):
                    suffix = [a for a in links[pidx + 1 :] if a.owner is C]
                    if self.pass_through(C, link, suffix):
                        return True
                    if not (all(price(opt) > self.T for opt in link.options)):
                        raise AssertionError(
                            "all(price(opt)>self.T for opt in link.options)"
                        )
                    leave = True
                    break
                g0 = frozen[link]
                crossing = (
                    link.kind != "head"
                    and end < len(order)
                    and order[end - 1] in link.options
                    and order[end] in link.options
                )
                if entered:
                    if not (crossing):
                        raise AssertionError("crossing")
                entered = entered or (crossing and h <= F(2, self.B))
                while True:
                    g, delta = self.direct(link)
                    if not (x + g <= self.G and x >= u):
                        raise AssertionError("x+g<=self.G and x>=u")
                    if delta is None:
                        x += g
                        u += g0
                        break
                    self.count["regular failures"] += 1
                    r, y = C.best[link]
                    if not (r <= x):
                        raise AssertionError("r<=x")
                    if entered:
                        p = 0
                        self.count["tail"] += 1
                    elif delta == inf:
                        p = 1
                    else:
                        p = min(
                            1,
                            F(
                                ceil(
                                    self.M
                                    * self.a
                                    * delta
                                    / min(u + self.eta * self.T, h * self.T)
                                ),
                                self.M,
                            ),
                        )
                    nu = 2 * p - p * p
                    Z = g + nu * u
                    Y = min(self.T, Z)
                    if not (0 <= Y <= self.T):
                        raise AssertionError("0<=Y<=self.T")
                    if not (Z <= self.G):
                        raise AssertionError("Z<=self.G")
                    if not (0 <= Z - Y <= 2 * self.eta * self.T):
                        raise AssertionError("0<=Z-Y<=2*self.eta*self.T")
                    if len(self.Y) == prior_records:
                        if not (Y <= w <= q + J):
                            raise AssertionError("Y<=w<=q+J")
                        if not (max(0, H - q) <= abs(H - self.D) + abs(Y - self.D) + J):
                            raise AssertionError(
                                "max(0,H-q)<=abs(H-self.D)+abs(Y-self.D)+J"
                            )
                        self.count["first records"] += 1
                    if not entered:
                        expected = p * u + (1 - p) * delta if p < 1 else u
                        if not (expected <= nu * u + self.eta * self.T):
                            raise AssertionError("expected<=nu*u+self.eta*self.T")
                    self.Y.append(Y)
                    if link not in C.exposed or r == 0 or delta == inf:
                        c = F(1)
                    else:
                        c = min(
                            1,
                            F(4 * self.a * self.B * delta, g)
                            + F(4 * self.a * delta, r)
                            + F(2, self.M),
                        )
                    rho = g + c * r
                    if c == 1 or h * self.T >= F(g, self.B):
                        if not (Z - rho <= 2 * p * max(0, u - r)):
                            raise AssertionError("Z-rho<=2*p*max(0,u-r)")
                    elif p:
                        self.count["exposed exception"] += 1
                        if not (not crossing):
                            raise AssertionError("not crossing")
                        if not (u <= r + J):
                            raise AssertionError("u<=r+J")
                        if not (x - u <= h * self.T):
                            raise AssertionError("x-u<=h*self.T")
                        if not (g0 >= g - h * self.T):
                            raise AssertionError("g0>=g-h*self.T")
                    if p and u > r + J:
                        self.count["premium"] += 1
                        if not (crossing and h > F(2, self.B)):
                            raise AssertionError("crossing and h>F(2,self.B)")
                        if not (pos[y] >= end):
                            raise AssertionError("pos[y]>=end")
                    cut = min(pos[opt] for opt in link.options)
                    isright = self.cover and C.critical and cut > pos[C.wit]
                    if isright:
                        self.count["residual bound checked"] += 1
                        self.right += 1
                        if not (C.m <= q <= C.t):
                            raise AssertionError("C.m<=q<=C.t")
                        if not (pos[C.earlier] < cut):
                            raise AssertionError("pos[C.earlier]<cut")
                        if not (costs[C.earlier] <= C.t):
                            raise AssertionError("costs[C.earlier]<=C.t")
                        if q > C.static_t:
                            self.count["obsolete bound exceeded"] += 1
                        if C.t > C.static_t:
                            self.count["changed bound in use"] += 1
                    if self.cover:
                        if C.critical and C.wit in link.options:
                            self.large += self.D
                        elif isright:
                            self.large += self.D
                        else:
                            self.used_slack += max(0, rho - Z)
                            self.linear += max(0, self.D - rho)
                            if not (
                                max(0, self.D - Y)
                                <= max(0, self.D - rho) + max(0, rho - Z)
                            ):
                                raise AssertionError(
                                    "max(0,self.D-Y)<=max(0,self.D-rho)+max(0,rho-Z)"
                                )
                    if self.cover:
                        discrepancy = max(0, self.D - rho) ** 2

                        def square(y):
                            return min(self.D**2, (self.D - y) ** 2)

                        if not (discrepancy <= c * square(g + r) + (1 - c) * square(g)):
                            raise AssertionError(
                                "discrepancy <= c*square(g+r)+(1-c)*square(g)"
                            )
                    V = F(1 + self.rng.getrandbits(self.M.bit_length() - 1), self.M) / b
                    marked = V <= 1
                    if marked:
                        marks[pos[chosen]].append(V)
                        if isright and V <= max(F(1, self.B), 1 - F(self.D, self.T)):
                            strong_price = q + J
                            self.count["strong"] += 1
                    if self.active(link):
                        activation[cut] = link
                    signaled = (
                        self.rng.getrandbits(self.M.bit_length() - 1) < p * self.M
                    )
                    self.records.append((Y, p, V, entered, signaled))
                    if marked or self.active(link) or signaled:
                        leave = True
                        break
                    if entered:
                        if tail + delta > self.eta * self.T:
                            tail_price[end] = q + self.eta * self.T
                            self.count["tail return"] += 1
                            leave = True
                            break
                        tail += delta
                    else:
                        if ordinary + delta > h * self.T:
                            self.count["overflow"] += 1
                            leave = True
                            break
                        ordinary += delta
                if leave:
                    break
            if not leave:
                if not (x <= self.G):
                    raise AssertionError("x<=self.G")
                return True
            self.rewind(base)
            if not (self.v == C.s):
                raise AssertionError("self.v==C.s")
            if not (len(self.w.known) > old):
                raise AssertionError("len(self.w.known)>old")

    def cap(self, T):
        self.T = F(T)
        self.G = (1 + 2 * self.eta) * self.T
        self.cover = self.T >= self.D
        self.used = set()
        self.called = set()
        self.pos = {}
        self.Y = []
        self.blocks = {}
        self.large = self.linear = self.used_slack = self.right = 0
        self.update_residual(self.root)
        before = len(self.w.known)
        if self.expr.shortest(self.w.known)[0] > self.T:
            self.count["empty caps"] += 1
            result = False
        else:
            result = self.search(self.root)
            if not (result or len(self.w.known) > before):
                raise AssertionError("result or len(self.w.known)>before")
        if not (self.v == (self.expr.t if result else self.expr.s)):
            raise AssertionError("self.v==(self.expr.t if result else self.expr.s)")
        if not (result or not self.stack):
            raise AssertionError("result or not self.stack")
        if not (len(self.called) <= 1 + 2 * len(self.saturated)):
            raise AssertionError("len(self.called)<=1+2*len(self.saturated)")
        for j, H in self.blocks.items():
            if j > 1:
                if not (
                    j * (H - self.D) ** 2
                    <= 2 * sum((y - self.D) ** 2 for y in self.Y[j // 2 - 1 : j - 1])
                ):
                    raise AssertionError(
                        "j*(H-self.D)**2<=2*sum((y-self.D)**2 for y in self.Y[j//2-1:j-1])"
                    )
        if not result:
            if not (self.expr.shortest(self.w.known)[0] > self.T):
                raise AssertionError("self.expr.shortest(self.w.known)[0]>self.T")
        if self.cover:
            if not (result):
                raise AssertionError("result")
            lhs = sum(
                j * self.D * max(0, self.D - H) / self.T for j, H in self.blocks.items()
            )
            if not (lhs <= 2 * (self.linear + self.used_slack + self.large)):
                raise AssertionError("lhs<=2*(self.linear+self.used_slack+self.large)")
        self.count["caps"] += 1
        self.count["search calls"] += len(self.called)
        return result

    def finish(self):
        shift = self.rng.getrandbits(self.grid.bit_length() - 1)
        step = F(self.grid + 1, self.grid)
        budget = self.m * step**shift
        used = 0
        while True:
            if not (budget < 3 * self.D):
                raise AssertionError("budget<3*self.D")
            used += budget
            if self.cap(budget):
                if not (used <= 6 * self.D):
                    raise AssertionError("used<=6*self.D")
                if not (self.failures == self.w.known):
                    raise AssertionError("self.failures==self.w.known")
                if not (self.count["direct failures"] == len(self.failures)):
                    raise AssertionError(
                        'self.count["direct failures"]==len(self.failures)'
                    )
                if not (
                    self.count["direct failures"]
                    == self.count["regular failures"] + self.count["pass failures"]
                ):
                    raise AssertionError(
                        'self.count["direct failures"]==self.count["regular failures"]+self.count["pass failures"]'
                    )
                return
            budget *= step**self.grid
