-- Prove2me | Theorems.hex_ef.hex_08.Thm_PositivityTheory_HtPt_Farsharp_smul_mem_range_dlogLinear
-- name    : PositivityTheory.HtPt.Farsharp.smul_mem_range_dlogLinear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:35:12.918688+00:00
-- url     : https://prove2.me/theorems/ef080482-7ad2-46ef-b87e-809a6ad29e3f
-- title:
--   Farsharp: smul mem range dlog Linear
-- statement:
--   The Farsharp construction uses the smul mem range dlog Linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Farsharp.lean#L71-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Farsharp.lean#L71-L101

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
import Definitions.hex_e1.hex_56.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpB
import Definitions.hex_53.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Farsharp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O)
  (hp : v (p : C) < 1)
include hv hp

theorem PositivityTheory.HtPt.Farsharp.smul_mem_range_dlogLinear [Algebra ℤ_[p] O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (G : PDivGroup p O) (κ : O) (hκ : v (algebraMap O C κ) ^ (p - 1) ≤ v (p : C)) (w : G.omega) :
    κ • w ∈ LinearMap.range (dlogLinear G) := by sorry
