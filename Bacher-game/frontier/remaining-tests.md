# Which tests remain for two aligned additions?

Let S be any finite positive seed. Let x and y be distinct [aligned hits](mixed-triples.md). In particular, adding either heap separately preserves the property that every nonempty subset is losing (P), and every old heap a divides x and y with even quotient.

Then adding both heaps together succeeds **if and only if** both conditions hold.

1. The pair {x,y} is P.
2. For every subset C of S with at least two members, C ∪ {x,y} is P.

Indeed, any subset that omits a new heap is handled by an individual success. With both new heaps, a subset contains either no old heap, one old heap, or at least two old heaps. The one-old-heap test is exactly the pair outcome by scaling the [unit-anchor triple classification](https://github.com/lefttosolve2/open-math-agents/pull/157099) and `BCert.aligned_triple`. Thus no triple test is left over.

If S has at most one heap, the pair decides joint success. If S has exactly two heaps, the only further test is the full four-heap position. Larger seeds retain all their tests with at least two old heaps. These statements concern two additions to a fixed seed. They do not establish joint success for a whole infinite family.

`AlignedJoint.lean` imports `MixedExtension`. The main theorem is `BCert.joint_iff` and its two specializations are `BCert.small_joint_iff` and `BCert.two_joint_iff`. An arbitrary rule-consistent outcome set can be used for the right-hand tests because `BCert.same_outcome` identifies its answers with those of every such set.
