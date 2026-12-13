-- Prove2me | Theorems.hex_f5.hex_c5.Thm_ConstTimeSurgeryHGP_lemma_5
-- name    : ConstTimeSurgeryHGP.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:27.835302+00:00
-- url     : https://prove2.me/theorems/f5c5b1c7-30ba-5e7e-9244-890c4b51d275
-- title:
--   Lemma 5: $\operatorname{cone}(f\otimes\mathrm{id}_D)\cong(\operatorname{cone}(f)\otimes D)_\bullet$
-- statement:
--   Let $A_\bullet$, $C_\bullet$, $D_\bullet$ be based chain complexes over $\mathbb F_2$ and let $f:A_\bullet\to C_\bullet$ be a chain map, which induces the chain map $f\otimes\mathrm{id}_D:(A\otimes D)_\bullet\to(C\otimes D)_\bullet$. Then
--
--   $$
--   \operatorname{cone}(f\otimes\mathrm{id}_D)\cong(\operatorname{cone}(f)\otimes D)_\bullet,
--   $$
--
--   and the isomorphism is the identity regrouping of basis vectors: $a\otimes e\in A_{p-1}\otimes D_q$ and $c\otimes e\in C_p\otimes D_q$ on the left correspond to the same vectors on the right. It preserves degrees and every entry of the boundary matrices.
--
--   The lemma identifies each deformed code of the mission with the tensor product of a one-dimensional cone with $D_\bullet$, which reduces its homology and distances to those of the one-dimensional cone.
--
--   **Formalization Note** The complexes are arbitrary based complexes (any number of nonzero terms). The isomorphism is a `BasedIso`: a bijection of basis cells preserving degrees and boundary entries, required to send `inl (a, e)` to `(inl a, e)` and `inr (c, e)` to `(inr c, e)`.
--
--   Differences from the source:
--   - reading: "$\cong$" (an isomorphism of chain complexes) → a based isomorphism equal to the identity regrouping of bases; reason: the proof states that the isomorphism is the identity map between the graded vector spaces; a based isomorphism is in particular a chain isomorphism.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Lemma 5 (eq. (43)), p. 11; proof Appendix A, eqs. (A1)-(A13), p. 22

import Mathlib
import Definitions.hex_15.hex_4b.Def_ConstTimeSurgeryHGP_MappingCone
import Definitions.hex_fb.hex_61.Def_ConstTimeSurgeryHGP_TensorProduct

namespace ConstTimeSurgeryHGP

/-- Lemma 5 (arXiv:2603.02157v1, p. 11, proof p. 22): for every chain map `f : A• → C•` and
every complex `D•`, `cone(f ⊗ id_D) ≅ (cone(f) ⊗ D)•`, the isomorphism being the identity
regrouping of basis cells `A_{p-1} ⊗ D_q ⊕ C_p ⊗ D_q`. -/
theorem lemma_5 {A C : BasedComplex} (f : ChainMap A C) (D : BasedComplex) :
    ∃ φ : BasedIso (cone (f.tensorId D)) (tensor (cone f) D),
      (∀ (a : A.Cell) (e : D.Cell),
        φ.e (Sum.inl (a, e) : (cone (f.tensorId D)).Cell) = ((Sum.inl a, e) : (tensor (cone f) D).Cell)) ∧
      (∀ (c : C.Cell) (e : D.Cell),
        φ.e (Sum.inr (c, e) : (cone (f.tensorId D)).Cell) = ((Sum.inr c, e) : (tensor (cone f) D).Cell)) := by sorry

end ConstTimeSurgeryHGP
