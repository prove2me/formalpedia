-- Prove2me | Theorems.hex_f2.hex_21.Thm_GlobalTheory_OnePlace_Ident_subst_jetZ_lin
-- name    : GlobalTheory.OnePlace.Ident.subst_jetZ_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:49.305443+00:00
-- url     : https://prove2.me/theorems/f221a39d-0967-5ded-a081-7e6745040af1
-- title:
--   Ident: subst jet Z lin
-- statement:
--   The Ident construction uses the subst jet Z lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubstSumCMul.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubstSumCMul.lean#L93-L100

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_a7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetZ
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Definitions.hex_c4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstSumCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU GlobalTheory.OnePlace Classical
noncomputable section
open GlobalTheory GlobalTheory.OnePlace GlobalTheory.OnePlace.Ident
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OnePlace.Ident.subst_jetZ_lin {n' r0 r1 : ℕ} [NeZero n'] (S : Finset (Fin n')) (c : Fin n' → ℂ_[p]) (a : Fin r0) (b : Fin r1) :
    subst (jetZ p n' r0 r1) (∑ s ∈ S, C (c s) * (X (s, a, b) : MvPowerSeries (Zidx n' r0 r1) ℂ_[p])) =
      subst (fun u : ZMod n' => (X (u, a, b) : MvPowerSeries (ZMod n' × Fin r0 × Fin r1) ℂ_[p]))
        (∑ s ∈ S, C (c s) * GlobalTheory.ThStr.laS p n' ((s.val : ℕ) : ZMod n')) := by sorry
