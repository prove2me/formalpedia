-- Prove2me | Theorems.hex_f9.hex_3d.Thm_GlobalTheory_NegDefStab_unitary_of_negative_definite
-- name    : GlobalTheory.NegDefStab.unitary_of_negative_definite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:49.343265+00:00
-- url     : https://prove2.me/theorems/f93d3165-215f-5e8b-8666-3cd5ba7b8fa3
-- title:
--   Neg Def Stab: unitary of negative definite
-- statement:
--   The Neg Def Stab construction uses the unitary of negative definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegDefiniteSelfDualStabilizerVolumeOne.lean#L19-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegDefiniteSelfDualStabilizerVolumeOne.lean#L19-L52

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_50.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousGrpHom
import Definitions.hex_2e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NegDefStab

theorem GlobalTheory.NegDefStab.unitary_of_negative_definite {n m : ℕ} (e : Fin m ≃ Fin 0 ⊕ Fin n) (A : Matrix (Fin 0 ⊕ Fin n) (Fin m) ℂ)
    (Jt X : Matrix (Fin m) (Fin m) ℂ) (hJ : IsUnit Jt.det)
    (hA : A.conjTranspose * Formalism.UG.Jpq 0 n * A = Jt)
    (hX : X.conjTranspose * Jt * X = Jt) : ∃ b : Formalism.BasicNotions.UpqT 0 n, Formalism.BasicNotions.UpqT.mat b * A = A * X := by sorry
