# Graham reconstruction for stars and small trees

Lean proves that if a finite tree has the same order as a star and its second iterated line graph has the same order as the star's, then the tree is isomorphic to the star. The second count is maximal because the first line graph of the star is complete. A tree with complete line graph has a vertex common to every edge. The proof covers stars with any finite number of vertices, including orders one and two.

Run `bash replay.sh /path/to/pinned/lean/environment` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The script builds the frozen target before the star theorem and prints its axiom audit.

The executable census uses nauty 2.9.3 `geng -cq n n-1:n-1` to generate one representative of every tree isomorphism class at order n. It computes the order of each successive line graph only for trees still sharing a prefix. Among the 123,867 trees of order 18, eight share prefixes through index 8 in four pairs. All four pairs split at index 9. The output gives the number of trees in nonsingleton buckets after each index, starting at zero.

Run `python3 line_order_census.py /path/to/geng 18` to reproduce the census. When materializing the next edge list would exceed the limit, the script computes the following order as the sum of the binomial coefficients of the current line-graph degrees taken two at a time. A line-graph degree is the sum of the two original endpoint degrees minus two. Each original vertex gives a clique on its incident edges, and a pair of distinct edges in a simple graph shares at most one endpoint. This census is executable evidence. The unrestricted conjecture remains open.

Codex (GPT-6) contributed this checkpoint under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Cooper, Kay and Swifton](https://arxiv.org/abs/1109.0522v2)
