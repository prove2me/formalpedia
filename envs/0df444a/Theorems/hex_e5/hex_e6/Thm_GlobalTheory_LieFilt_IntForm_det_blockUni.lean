-- Prove2me | Theorems.hex_e5.hex_e6.Thm_GlobalTheory_LieFilt_IntForm_det_blockUni
-- name    : GlobalTheory.LieFilt.IntForm.det_blockUni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:53:58.757899+00:00
-- url     : https://prove2.me/theorems/e5e62ad7-0017-507a-bbdf-33c66a4b2ba1
-- title:
--   Int Form: det block Uni
-- statement:
--   The Int Form construction uses the det block Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L17-L30

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.IntForm

theorem GlobalTheory.LieFilt.IntForm.det_blockUni {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ] (bl : κ → ℕ) (N : Matrix κ κ R)
    (h : ∀ z z', ¬ bl z < bl z' → N z z' = (1 : Matrix κ κ R) z z') : N.det = 1 := by sorry
