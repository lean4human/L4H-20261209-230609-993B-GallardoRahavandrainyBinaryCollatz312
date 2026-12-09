# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo–Rahavandrainy Conjecture 3.12 on equal-degree blocks in binary polynomial Collatz sequences

## Original statement

    Work in $\mathbb{F}_2[x]$ and let $M=x^2+x+1$. A polynomial is odd if it is coprime to $x(x+1)$. For a nonzero polynomial $S$, let $\operatorname{odd}(S)=S/(x^{v_x(S)}(x+1)^{v_{x+1}(S)})$, where the two valuations are the multiplicities of $x$ and $x+1$ in $S$.
    
    For a natural number $n\ge 2$, start at $A=x^n+x+1$. Put $A_1=\operatorname{odd}(A)$ and $A_{2k+3}=\operatorname{odd}(1+MA_{2k+1})$ for $k\ge 0$. The odd subsequence runs from $A_1$ through its first occurrence of $1$.
    
    Let $s$ be the greatest integer such that $n-2^{s+1}\ge 1$. Prove that for every positive integer $t\le s-1$, the odd subsequence contains a block of $2^t$ consecutive terms of the same positive degree $d_t$. For $t=1$ the specified terms are $A_5,A_7$. For $t=2$ they are $A_9,A_{11},A_{13},A_{15}$. For positive $t$, the condition $t\le s-1$ is equivalent to $2^{t+2}<n$.

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, On Collatz Conjecture for binary polynomials, arXiv:2308.01181v2 (2023). §3.10, Conjecture 3.12, p. 15. The examples are on p. 16. The transformation is defined in §1, p. 2.

## Definitions and assumptions

    $n$ is a natural number with $n\ge 2$, $A=x^n+x+1$ in $\mathbb{F}_2[x]$, and $t$ is a positive integer with $2^{t+2}<n$.
