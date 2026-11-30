-- Prove2me | Theorems.hex_f9.hex_53.Thm_GlobalTheory_HilbAff_exists_unique_lift
-- name    : GlobalTheory.HilbAff.exists_unique_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:05.863228+00:00
-- url     : https://prove2.me/theorems/f953f05a-34f0-43c0-b263-b3d30d4c0d85
-- title:
--   Hilb Aff: exists unique lift
-- statement:
--   The Hilb Aff construction uses the exists unique lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentable.lean#L20-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineHilbertChartRepresentable.lean#L20-L100

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
import Definitions.hex_d2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorBasisCriterion
import Definitions.hex_ef.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestricStatement
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealsEqOfSpanIndependent
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingMapFromAffineOpens
import Definitions.hex_93.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisQuotientTensorBaseChangeStatement
import Definitions.hex_53.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertTensorToSubschemeSectionsSurjectiveStatement
import Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafEqOfKerTensorToSubschemeSectionsStatement
import Definitions.hex_b6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMapStatement
import Definitions.hex_6a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfQuotientBasisStatement
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHomStatement
import Definitions.hex_86.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HilbAff
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

theorem GlobalTheory.HilbAff.exists_unique_lift (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
    (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) (C : Type) [CommRing C] [Algebra A C]
    (J : Ideal (C ⊗[A] B))
    (hli : LinearIndependent C (fun k => Ideal.Quotient.mk J ((1 : C) ⊗ₜ[A] e (σ k))))
    (hsp : Submodule.span C (Set.range (fun k => Ideal.Quotient.mk J ((1 : C) ⊗ₜ[A] e (σ k)))) = ⊤)
    (huniv : ∀ (A' : Type) [CommRing A'] [Algebra A A'] (J' : Ideal (A' ⊗[A] B)),
      LinearIndependent A' (fun k => Ideal.Quotient.mk J' ((1 : A') ⊗ₜ[A] e (σ k))) →
      Submodule.span A' (Set.range (fun k => Ideal.Quotient.mk J' ((1 : A') ⊗ₜ[A] e (σ k)))) = ⊤ →
      ∃! φ : C →ₐ[A] A', J' = J.map (Algebra.TensorProduct.map φ (AlgHom.id A B)))
    (hgood : Good A B r (Spec.map (CommRingCat.ofHom (algebraMap A C))) (xI A B C J))
    (Z : Scheme.{0}) (g : Z ⟶ Spec (CommRingCat.of A)) (I : (pullback (str A B) g).IdealSheafData)
    (hI : Good A B r g I)
    (hy : ∀ U : Z.affineOpens, letI := (secAlg A g U).toAlgebra
      Function.Bijective fun c : Fin r → Γ(Z, U) => kappa A B g I U (∑ k, c k ⊗ₜ[A] e (σ k))) :
    ∃! h : Z ⟶ Spec (CommRingCat.of C), (functor A B r).map h.op
      (⟨Spec.map (CommRingCat.ofHom (algebraMap A C)), ⟨xI A B C J, hgood⟩⟩ :
        (functor A B r).obj (op (Spec (CommRingCat.of C)))) = ⟨g, ⟨I, hI⟩⟩ := by sorry
