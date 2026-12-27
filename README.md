# Exact signed-sum norms for the tetrahedron edge axes

## Original statement

The six displayed vectors have length $1/\sqrt{10}$ and unit directions with frame operator $2I_3$. The squared signed-sum norms are $1/5$, $3/5$, and $1$ for respectively $24$, $16$, and $24$ sign vectors, and the tuple has $M=1$ and $L=6/\sqrt{10}$.

## Source or original work

Ion Nechita and Monique Laurent, December 2026 preprint on the most incompatible dichotomic qubit measurements, arXiv version one.

## Definitions and assumptions

Take the six vectors $x_i$ from equation (5.11). These are $(1,\pm1,0)$, $(1,0,\pm1)$ and $(0,1,\pm1)$ divided by $\sqrt{20}$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5. Six settings

https://arxiv.org/pdf/2612.36545v1

Paper 6b30dbb602cdd4afa4a51587 / 6 / six-settings

SHA-256: 298681ee2d8578d3ab3060aa4cad138bd71483e73a9fa7c53e6174f128c7d05d

Section 5, Proposition 5.4, equation 5.11 and signed-sum counts, page 18

Then $\|x_i\|=1/\sqrt{10}$ for all $i$, the unit directions satisfy $\sum_i u_i u_i^{\mathsf T}=2I_3$, and the 64 squared signed-sum norms $\|\sum_i\varepsilon_i x_i\|^2$ take the value $1/5$ for 24 sign vectors, $3/5$ for 16 and $1$ for 24. In particular $M(x)=1$ and $L(x)=6/\sqrt{10}$, so $x$ attains equality in (5.9).
