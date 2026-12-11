# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dekking–Keane conjecture on the frequency of three consecutive zeros

## Original statement

    In the first arXiv version of the paper, the Thue–Morse two-block substitution is given by
    $$\kappa_{\mathrm{TM}}(00)=001,\qquad \kappa_{\mathrm{TM}}(01)=010,\qquad \kappa_{\mathrm{TM}}(10)=101,\qquad \kappa_{\mathrm{TM}}(11)=110.$$
    Let $x=x^{(00)}=x_0x_1\cdots$ be its infinite binary fixed point starting with $x_0=x_1=0$. The substitution acts on consecutive disjoint pairs starting at index zero. For every $n\in\mathbb{N}$, the fixed point satisfies
    $$x_{3n}=x_{2n},\qquad x_{3n+1}=x_{2n+1},\qquad x_{3n+2}=1-x_{2n+1}.$$
    Does the factor $000$ have limiting frequency $1/12$ in $x$? The conjecture asserts
    $$\lim_{N\to\infty}\frac{\#\left\{i\in\mathbb{N}\mid i+2<N,\ x_i=x_{i+1}=x_{i+2}=0\right\}}{N}=\frac{1}{12}.$$

## Source or original work

    Michel Dekking and Mike Keane, Two-block substitutions and morphic words, first arXiv version, Section 4. The substitution and fixed point are on page 5. The authors state the conjecture in the paragraph immediately before Conjecture 4 on page 6.

## Definitions and assumptions

    The natural numbers include zero. The limit runs over all positive integer prefix lengths $N$. Count each starting position whose three letters lie in the prefix, including overlapping occurrences. The ratio is taken in $\mathbb{R}$.
