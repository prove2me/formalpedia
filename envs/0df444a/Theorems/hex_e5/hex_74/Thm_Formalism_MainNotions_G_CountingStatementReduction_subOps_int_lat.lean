-- Prove2me | Theorems.hex_e5.hex_74.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_int_lat
-- name    : Formalism.MainNotions.G.CountingStatementReduction.subOps_int_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:21.155855+00:00
-- url     : https://prove2.me/theorems/e574a524-e63f-43b0-ae3f-2fc1db3ddf03
-- title:
--   Counting Statement Reduction: sub Ops int lat
-- statement:
--   The Counting Statement Reduction construction uses the sub Ops int lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1236-L1261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1236-L1261

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.subOps_int_lat (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (N r n : ℕ) (hn : 0 < n) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (φ : Fin n → Fin r) (hφ : Function.Injective φ)
    (hEx : ∀ lam : Fin n → ℤ, ∃ e, IsIsoProjSet (subOps (KK O) Lt S φ) {lam} e)
    (d : Fin N → ℕ) (T : Set (Fin n → ℤ)) (e : Module.End (KK O) (MvPolynomial (Fin N × Fin r) (KK O)))
    (he : IsIsoProjSet (subOps (KK O) Lt S φ) T e) (e1 : ℕ)
    (he1 : N0 n * Nat.log p (2 * degIn d S + n - 1) ≤ e1) :
    ∀ F ∈ Pol (KK O) r d,
      (F ∈ IntPol O (Fin N × Fin r) → ((p : KK O) ^ e1) • e F ∈ IntPol O (Fin N × Fin r)) ∧
      (InBB (O := O) p F → InBB (O := O) p (((p : KK O) ^ e1) • e F)) := by sorry
