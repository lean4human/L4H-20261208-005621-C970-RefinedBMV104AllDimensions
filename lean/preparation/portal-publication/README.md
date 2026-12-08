# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The refined Bessis–Moussa–Villani lower bound at (10,4) in all finite dimensions

## Original statement

    Let $H,K\in M_d(\mathbb C)$ be Hermitian and put $A=e^H$, $B=e^K$. Let $S_{14,4}(A,B)$ be the sum of the $\binom{14}{4}=1001$ ordered matrix products with ten copies of $A$ and four copies of $B$. Does the lower bound
    $$
    \operatorname{Tr} e^{10H+4K} \le \frac{1}{1001}\operatorname{Tr} S_{14,4}(e^H,e^K)
    $$
    hold for every finite dimension $d$ and every such pair $H,K$?

## Source or original work

    Daniel Hägele, arXiv:2611.00129v1 (29 October 2026), §1, p. 2, the left inequality in Equation (1), labelled (L_{n,m}), specialized to (10,4). The paper describes the general lower bound as open and Theorem 1 gives the cases proved there. Lemma 2 on p. 3 gives the implication from the stronger positive-semidefinite product comparison.

## Definitions and assumptions

    Both matrices are complex Hermitian and have the same finite size. The exponential is the matrix exponential, and the trace is unnormalized. Each choice of four positions for B contributes one word, including when different words evaluate to equal matrices. Reversing a word takes its trace to the complex conjugate, so the full sum is real. The trace of the Hermitian exponential on the left is real as well. If the empty matrix size is included, both traces vanish there.
