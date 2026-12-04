-- Prove2me | Theorems.hex_e7.hex_16.Thm_Formalism_IndefR_Fock_DRho_hasDerivAt_heis
-- name    : Formalism.IndefR.Fock.DRho.hasDerivAt_heis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:06:04.253075+00:00
-- url     : https://prove2.me/theorems/e7165ef6-a2be-5eef-b9ba-bf807f0bc6c7
-- title:
--   DRho: has Deriv At heis
-- statement:
--   The DRho construction uses the has Deriv At heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L594-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L594-L624

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fock.DRho.hasDerivAt_heis (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (x : WO S T) (hd : DifferentiableAt ℝ (G f x) 0)
    (v : V D T.rank S.rank) :
    HasDerivAt (fun t : ℝ => heisO ψ S T (Lb D _ _ (t • v)) f x)
      (-(Real.pi : ℂ) * Complex.I * (phR S T x v : ℂ) * f x + fderiv ℝ (G f x) 0 v) 0 := by sorry
