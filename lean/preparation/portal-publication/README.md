# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin's OEIS A229531 recurrence for one-defect three-colour strips of width five

## Original statement

    For positive integers $n$, let $a(n)$ be the number of colourings of an $n\times 5$ array using colours $0,1,2$, with exactly one monochromatic bond and with colours introduced in row-major $0,1,2$ order, as specified below. Prove or disprove the empirical recurrence in OEIS A229531 for every integer $n\ge 14$.
    
    $$\begin{aligned}
    a(n)={}&28a(n-1)-286a(n-2)+1290a(n-3)-2373a(n-4)\\
    &+304a(n-5)+3551a(n-6)-2846a(n-7)-546a(n-8)\\
    &+1308a(n-9)-505a(n-10)+76a(n-11)-4a(n-12).
    \end{aligned}$$

## Source or original work

    R. H. Hardin, OEIS A229531 (entry dated 25 September 2013), NAME and FORMULA (first empirical recurrence).

## Definitions and assumptions

    For row indices $1\le i\le n$ and column indices $1\le j\le 5$, the bonds are $(i,j)$ to $(i,j+1)$, $(i,j)$ to $(i+1,j+1)$, and $(i,j+1)$ to $(i+1,j)$ whenever their endpoints belong to the array. Each bond is counted once, and vertical bonds are excluded. A mistake is a bond whose two colours agree. Row-major order reads each row from left to right, proceeding from top to bottom. For every site with colour $c$, each colour $b<c$ must already have appeared at an earlier site. This is the rule for introducing colours in order $0,1,2$.
