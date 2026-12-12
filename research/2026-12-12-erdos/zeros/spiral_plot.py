"""Emit a TikZ diagram of computed roots in rotated coordinates."""
import math
from check_derivatives import locate_zero, model


def panel(b, shift):
    n = b*b
    print(r"\begin{scope}[xshift=" + str(shift) + "cm]")
    print(r"\draw[ink!28,thin] (-2.1,0)--(2.1,0) (0,-2.1)--(0,2.1);")
    for rho in (0.5, 1, 1.5, 2):
        print(r"\draw[ink!30,thin] (0,0) circle (" + str(rho) + ");")
    for m in range(b//2, 2*b):
        radius, _, angle = locate_zero(m, n, model(m, n))
        x, y = radius*math.cos(angle)/b, radius*math.sin(angle)/b
        print(fr"\fill[link] ({x:.6f},{y:.6f}) circle (1.30pt);")
    print(fr"\node[text=ink] at (0,-2.43) {{\small $n={n}$}};")
    print(r"\end{scope}")


if __name__ == "__main__":
    print(r"\begin{center}\begin{tikzpicture}[scale=1.48]")
    panel(32, 0)
    panel(256, 5.2)
    print(r"\end{tikzpicture}\end{center}")
