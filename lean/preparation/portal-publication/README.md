# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lagneau’s second conjecture on Fibonacci divisors of Lucas squares plus one

## Original statement

    For each nonnegative integer $m$, define
    $$a(m)=\left|\left\{d\in\mathbb{Z}_{>0}: d\mid (L_m^2+1),\ \exists k\in\mathbb{Z}_{\ge 0},\ d=F_k\right\}\right|.$$
    
    Prove that for every nonnegative integer $n$,
    $$a(6n+1)=a(6n+5)=2.$$

## Source or original work

    Michel Lagneau, The On-Line Encyclopedia of Integer Sequences, entry A339669 (December 12, 2020), Comments, Conjecture Two. The Example field specifies the counting convention.

## Definitions and assumptions

    The Fibonacci sequence has initial values $F_0=0$, $F_1=1$ and recurrence $F_{j+2}=F_{j+1}+F_j$. The Lucas sequence has initial values $L_0=2$, $L_1=1$ and recurrence $L_{j+2}=L_{j+1}+L_j$. The recurrences hold for every nonnegative integer $j$. Count distinct positive divisor values. In particular, the repeated Fibonacci value $F_1=F_2=1$ contributes only once.
