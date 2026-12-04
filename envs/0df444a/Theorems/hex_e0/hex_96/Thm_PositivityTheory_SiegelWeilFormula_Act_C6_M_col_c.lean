-- Prove2me | Theorems.hex_e0.hex_96.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_col_c
-- name    : PositivityTheory.SiegelWeilFormula.Act.C6.M.col_c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:23.181602+00:00
-- url     : https://prove2.me/theorems/e096f386-6b35-5b9f-b745-46b43d95c745
-- title:
--   M: col c
-- statement:
--   The M construction uses the col c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L36-L45

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}

theorem PositivityTheory.SiegelWeilFormula.Act.C6.M.col_c {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hN : NQ (Sum.inl i₀) (Sum.inr i₀) M)
    {c : Fin n ⊕ Fin n} (hcx : c ≠ Sum.inl i₀) (hcy : c ≠ Sum.inr i₀) (W : Fin n ⊕ Fin n → R) :
    ∑ r, M r c * W r = W c + M (Sum.inl i₀) c * W (Sum.inl i₀) := by sorry
