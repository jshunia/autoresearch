# Nested masks for Kazhdan–Lusztig polynomials

Joseph M. Shunia · December 11, 2026

This Lean 4 supplement checks part of the argument for the [nonrecursive interpretation problem in ProofAtlas](https://www.proofatlas.ai/open-problems/#problem-nonrecursive-combinatorial-interpretation-of-kazhdan-lusztig-polynomials). In the paper a position set survives when a linear form detects its column, annihilates all earlier columns, and vanishes on the image of a common transfer. Why should that set occur on any actual mask? And why should it persist when the endpoint goes down in Bruhat order?

The central results are [`uniqueSelectedMask`](KLMaskWitness.lean#L148-L152) and [`selectionDescends`](KLMaskWitness.lean#L155-L160). They work for any common set of relations on the coefficient space, including the transfer image of the paper. The main polynomial identity in Theorem 1.1 is a written theorem. These files do not construct the reflection representation, identify the two balance systems with the linear test, or formalize the Soergel and Elias–Williamson character results.

## From an endpoint to a mask

* **Proposition 5.1, reflection division.** [KLWordDivision](KLWordDivision.lean#L44-L74) builds a binary evaluation at each endpoint from two local rules on a letter. If evaluation at the lower endpoint is zero, [`divideAlongWord`](KLWordDivision.lean#L219-L224) produces a preimage for division by the edge label at the higher endpoint. [`cancelAlongWord`](KLWordDivision.lean#L227-L233) checks coprime cancellation in that image. These arguments do not require an endpoint basis.
* **Coxeter hypotheses.** [KLCoxeterLetters](KLCoxeterLetters.lean#L48-L63) uses Mathlib's `CoxeterSystem` and a characteristic-zero domain with a decomposition monoid structure. Each reflection has a nonzero positive-root label. Distinct reflections have relatively prime labels. A reflection negates its label and acts trivially modulo it. A simple reflection sends every other label to that of the conjugate reflection. [`RootData.letter`](KLCoxeterLetters.lean#L65-L177) derives the length-sign criterion and the two letter rules. [`coxeterWordDivision`](KLCoxeterLetters.lean#L188-L192) applies division to this data for any word.
* **Lemma 5.2, separating forms.** [KLLabelWitness](KLLabelWitness.lean#L47-L64) compares all position sets by the last differing position. The form's target is a module on which the last-letter shifts act by zero. [`separationReachesOrigin`](KLLabelWitness.lean#L184-L191) proves that a detected label determines a backward path ending at the identity. In the paper a degree-specific form extends by zero on other degrees.
* **Lemma 5.2 and Corollary 7.2, reconstruction and nesting.** [KLMaskWitness](KLMaskWitness.lean#L80-L143) recovers the actual bit at each position from its defect flag and the descent at the current endpoint. It also transports the separating form along a downward reflection whose root annihilates the target module. Iterating this one-edge result gives nesting along a Bruhat chain. The word, mask and defect flags are stored last position first. The earlier reconstruction rule for prescribed defect sets is due to [Jones and Woo, Lemma 3.4](https://arxiv.org/pdf/1011.1110#page=8).

## From a transfer to a dimension

* **Lemma 7.1.** [`topQuotientEquiv`](KLTopQuotient.lean#L49-L104) identifies the quotient by the block transfer with the top space. The complementary block must be invertible on a finite-dimensional space. Each composite through a nonnegative power of that block must be scalar on the top space, and the outgoing block must kill a nonzero vector there. The paper supplies these hypotheses and checks the grading. [`topQuotientFinrank`](KLTopQuotient.lean#L109-L115) gives the dimension identity.
* **Counting in Theorem 1.1.** [`orderedRank`](KLOrderedQuotient.lean#L44-L46) equates the final rank with the number of strict increases for a chain of spans formed by adjoining a vector at each step.
* The remaining files check smaller steps. [KLDefectFibres](KLDefectFibres.lean) and [KLJointDivision](KLJointDivision.lean) treat divisibility, rank and independence. [KLMaskSelection](KLMaskSelection.lean) includes the defect exponent and final flip identities. [KLTransferGraph](KLTransferGraph.lean) and [KLTransferQuotient](KLTransferQuotient.lean) treat the image and kernel of a block map.

## Build and verify

Use Elan and run these commands in this directory. The package pins Lean 4.32.2 and [Mathlib at 905b958](https://github.com/leanprover-community/mathlib4/tree/905b95818eb32af7874a58b427f50c1711a5e96c). It has no dependency on a ProofGraph installation.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
for file in KL*.lean; do
  lake env leanchecker "${file%.lean}" || exit 1
done
```

[Audit.lean](Audit.lean) imports the eleven modules together and checks the transitive axioms of 26 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The last loop replays every module in the kernel. The export uses file-local tactic syntax. The types and proof terms of all 26 declarations match the original checked versions.
