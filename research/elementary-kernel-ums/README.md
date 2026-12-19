# Reducing the exceptional order with an elementary 2-subgroup

Consider a family of size n with unique multiset sums in a group of order 23·2^(n−5). Suppose the group surjects onto a group of order 23 with kernel killed by two. Lean proves that if n ≥ 5, such an example yields another of the same form with family size between 5 and 23, inclusive.

When n > 23, two entries have the same image in the group of order 23. Unique multiset sums make the entries distinct, so their difference is a nonzero element of order two. Relabeling puts those entries first and second. Genkin's quotient lemma deletes the first entry and quotients by that difference while preserving unique multiset sums. The group order halves, the map onto the order-23 group descends, and its new kernel is still killed by two. Iteration gives the bound on family size.

This reduction addresses the exceptional order in the cited discussion when the Sylow 2-subgroup is elementary abelian. Genkin reports the gap bound through size seven, which leaves sizes 8 through 23 for this case. The general gap conjecture remains open. [Exceptional-order reduction](https://github.com/lean4human/L4H-20261218-023836-3552-OrderGapForUniqueMultisetSumsInFiniteAbelianGroups/issues/3) · [Genkin, Lemma 9 and Conjecture 23](https://arxiv.org/html/2612.19109v1#S9)

With the topic's dependencies built, run from the repository root.

~~~sh
topic_root="$PWD"
proof_dir="$topic_root/research/elementary-kernel-ums"
cd "$topic_root/lean/environment"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  lean --trust=0 -o DyadicCollisions.olean DyadicCollisions.lean &&
  lean --trust=0 -o InvolutionQuotient.olean InvolutionQuotient.lean &&
  lean --trust=0 ElementaryKernelReduction.lean' sh "$proof_dir"
~~~

Lean 4.35.0 reports propext, Classical.choice and Quot.sound. Original contributions are licensed CC BY 4.0.

## Lower bound from pair differences and the elements killed by two

Let $G[2]=\{x\in G:2x=0\}$. For every UMS family of size $n$, Lean verifies $|G|+|G[2]|\ge n(n-1)+2$. Only reversed pairs with a difference of order two can share a nonzero ordered difference. Place one orientation in a separate copy of $G[2]$. Every ordered pair is then assigned a distinct element of $G\sqcup G[2]$, and zero is unused in each summand. [Pair-difference argument](https://github.com/lean4human/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/pull/3)

If some element is outside $G[2]$, this subgroup has at most half the order of $G$. Its order also divides $|G|$ and is either one or even. These restrictions imply the frozen lower bound for sizes three and four in this case. The general exponential gap remains open.

Build `PairDifferences` and `TorsionPairBound` against the frozen target using Lean 4.35.0, pinned Mathlib, `--trust=0` and warnings treated as errors. The new declarations use `propext`, `Classical.choice` and `Quot.sound`.
