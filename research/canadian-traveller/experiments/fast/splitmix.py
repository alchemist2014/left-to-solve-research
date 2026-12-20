"""Deterministic SplitMix64 source for the bridge benchmark."""

MASK = (1 << 64) - 1


class SplitMix64:
    """One fresh word per positive draw, using its most significant bits."""

    def __init__(self, seed):
        if type(seed) is not int or not 0 <= seed <= MASK:
            raise ValueError("expected an unsigned 64-bit seed")
        self.state = seed

    def getrandbits(self, bits):
        if type(bits) is not int or not 0 <= bits <= 64:
            raise ValueError("expected 0 to 64 bits")
        if not bits:
            return 0
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return (z ^ (z >> 31)) >> (64 - bits)
