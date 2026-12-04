-- Prove2me | Theorems.hex_fa.hex_34.Thm_Formalism_L2_DIV_valuation_of_entry_bounds
-- name    : Formalism.L2.DIV.valuation_of_entry_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:16.157955+00:00
-- url     : https://prove2.me/theorems/fa3446c2-8a4e-5d6e-a0a7-ef95d76fd6ed
-- title:
--   DIV: valuation of entry bounds
-- statement:
--   The DIV construction uses the valuation of entry bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/ValuationOfEntryBounds.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/ValuationOfEntryBounds.lean#L13-L31

import Definitions.hex_b3.hex_2f.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_PlaceInputAllEntries
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_67.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds

theorem Formalism.L2.DIV.valuation_of_entry_bounds {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df1 : DefSide Bs}
    (Dc : DefCols Df1) (u : Dc.Mem) (t : Bs.Tup) (Nu : Submodule (𝓞 K) (Fin (Dc.a u) → K))
    (w : HeightOneSpectrum (𝓞 K)) (sgw : ℝ) (l : ℕ) [Fact l.Prime] (ι : K →+* ℂ_[l])
    (X : PathData K l Bs.J (Fin (Dc.a u) → K) (Fin (Df1.nV t) → K)) (D : ℕ) (j1 : Bs.J) (s : Bs.J → ℝ)
    (hι : EmbAt w l ι)
    (hX : IsExpansion X ι (Dc.Pt u t) (Nu : Set (Fin (Dc.a u) → K)) (Df1.Mt t : Set (Fin (Df1.nV t) → K)))
    (hc : ColsInt X w (Nu : Set (Fin (Dc.a u) → K))) (hr : RowsInt X w (Df1.Mt t : Set (Fin (Df1.nV t) → K)))
    (hl : LastInt X) (hu : UnitsInt X) (hD : StabDvd X D j1)
    (he : ∀ π j, ‖X.e π j‖ ≤ ‖(l : ℂ_[l])‖ ^ (s j))
    (hs : sgw ≤ (ramw w : ℝ) * ∑ j, (s j - (padicValNat l D : ℝ))) :
    LocalValuationBoundAt Dc u t Nu w sgw := by sorry
