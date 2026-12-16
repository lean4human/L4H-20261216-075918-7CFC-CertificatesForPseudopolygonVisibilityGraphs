# Certificates for recognizing visibility graphs of pseudo-polygons

## Original statement

Does recognition of vertex visibility graphs of pseudo-polygons with a prescribed Hamiltonian boundary cycle belong to $\mathrm{NP}$? That is, do exactly the realizable inputs admit a binary certificate of polynomial length accepted by a fixed deterministic polynomial time verifier?

## Source or original work

Joseph O’Rourke and Ileana Streinu established NP membership for recognizing vertex visibility graphs of pseudo-polygons in 1997. Matt Gibson, Erik Krohn and Qing Wang later gave a characterization by assigning candidate blockers to invisible pairs.

## Definitions and assumptions

Use a simple graph on at least three vertices ordered along the supplied cycle. In the plane assign a proper simple pseudoline to each unordered vertex pair. It contains exactly those two vertices. Distinct pseudolines cross exactly once. The arcs between successive vertices form a simple closed boundary. Two distinct vertices are adjacent exactly when the arc between them on their pseudoline stays in the closed region.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Visibility Graph Recognition

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000017

File SHA-256: 33f1970836d4de5fea765dd48936eccc2ef877e592a5561be38e93a78de7f9f0

Problem 17, Partial and Related Results, membership in NP for pseudo-polygons

The problem is not even known to be in NP~\cite{o-cgc18-93},
although it is
for ``pseudo-polygon'' visibility
graphs~\cite{os-vepvgcr-97}.
