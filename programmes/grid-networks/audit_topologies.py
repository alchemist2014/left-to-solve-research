"""Independent audit: insert labelled leaves, then filter by the boundary order."""
from check import edge_sides, ordered_trees


def unrooted_signature(edges):
    neighbors = {}
    for a, b in edges:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    splits = set()

    def visit(node, parent):
        mask = 1 << node if node >= 0 else 0
        for child in neighbors[node]:
            if child != parent:
                mask |= visit(child, node)
        if 1 < mask.bit_count() < 7:
            splits.add(min(mask, 255-mask))
        return mask

    assert visit(-1, None) == 255
    return frozenset(splits)


trees = [[(0, -1), (1, -1), (2, -1)]]
for leaf in range(3, 8):
    vertex = 1-leaf
    trees = [tree[:j]+tree[j+1:]+[(a, vertex), (b, vertex), (leaf, vertex)]
             for tree in trees for j, (a, b) in enumerate(tree)]

signatures = {unrooted_signature(tree) for tree in trees}
assert len(trees) == len(signatures) == 10395


def contiguous(mask):
    shifted = ((mask << 1) & 255) | (mask >> 7)
    return (mask ^ shifted).bit_count() == 2


planar = {shape for shape in signatures if all(contiguous(mask) for mask in shape)}
ordered = set()
for tree in ordered_trees(1, 7):
    masks = [sum(1 << i for i in side) for side in edge_sides(tree) if 1 < len(side) < 7]
    ordered.add(frozenset(min(mask, 255-mask) for mask in masks))
assert ordered == planar and len(planar) == 132
print('All 10,395 labelled shapes checked. Both enumerations return the same 132.')
