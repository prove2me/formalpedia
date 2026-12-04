-- Prove2me | Theorems.hex_f3.hex_ca.Thm_GlobalTheory_JointHarm_DeltaEig_det_subst
-- name    : GlobalTheory.JointHarm.DeltaEig.det_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:24.879308+00:00
-- url     : https://prove2.me/theorems/f3ca5641-fa0d-50a8-9d5a-64a01fd7dd9f
-- title:
--   Delta Eig: det subst
-- statement:
--   The Delta Eig construction uses the det subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L12-L37

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.JointHarm.DeltaEig.det_subst {R : Type} [CommRing R] [Algebra ℂ R] {m n s : ℕ} (F : Fin m → Fin n → R)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (e : Fin s → Fin m) (f : Fin s → Fin n)
    (he : Function.Injective e) (hf : Function.Injective f)
    (hA : ∀ a β, A a (e β) ≠ 0 → ∃ γ, e γ = a) (hB : ∀ α b, B (f α) b ≠ 0 → ∃ γ, f γ = b) :
    (Matrix.of fun α β : Fin s => ∑ a, ∑ b, algebraMap ℂ R (A a (e β) * B (f α) b) * F a b).det =
      ((A.submatrix e e).det * (B.submatrix f f).det) • (Matrix.of fun α β : Fin s => F (e β) (f α)).det := by sorry
