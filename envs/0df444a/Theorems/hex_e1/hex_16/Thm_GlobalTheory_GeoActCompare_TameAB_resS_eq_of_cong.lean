-- Prove2me | Theorems.hex_e1.hex_16.Thm_GlobalTheory_GeoActCompare_TameAB_resS_eq_of_cong
-- name    : GlobalTheory.GeoActCompare.TameAB.resS_eq_of_cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:28.867129+00:00
-- url     : https://prove2.me/theorems/e116437c-81fb-561e-a873-57d4b40fb724
-- title:
--   Tame AB: res S eq of cong
-- statement:
--   The Tame AB construction uses the res S eq of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L98-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L98-L109

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameAB.resS_eq_of_cong {I : Ideal (𝓞 D.host.E)} (w : Formalism.L2.DIV.Pl D.host.E) (hw : I ≤ w.asIdeal)
    (s : LatticeBasisLifts.OAf D) (z : Af D.host.F ⊗[D.host.F] D.host.E) (hs : (s : EAf D) = swapAE D z) (a : 𝓞 D.host.E)
    (hz : z - (1 : Af D.host.F) ⊗ₜ (a : D.host.E) ∈ LevelLiftConditions.idealHat D I) :
    Formalism.L2.DIV.resS D.host.F w s = Ideal.Quotient.mk w.asIdeal a := by sorry
