-- Prove2me | Theorems.hex_f5.hex_8c.Thm_GlobalTheory_WeilSchrodinger_DiagLagr_diagCols_mul
-- name    : GlobalTheory.WeilSchrodinger.DiagLagr.diagCols_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:42:25.224507+00:00
-- url     : https://prove2.me/theorems/f58c0fb4-2b63-57f8-8c4a-62d00f2a4f02
-- title:
--   Diag Lagr: diag Cols mul
-- statement:
--   The Diag Lagr construction uses the diag Cols mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagLagrangian.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagLagrangian.lean#L15-L22

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagLagrangian
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DiagLagr

theorem GlobalTheory.WeilSchrodinger.DiagLagr.diagCols_mul {A : Type} [CommRing A] {n m : ℕ} (u : Matrix (Fin n) (Fin m) A) :
    ((diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) A).submatrix finSumFinEquiv.symm id) * u =
      u.submatrix (fold n) id := by sorry
