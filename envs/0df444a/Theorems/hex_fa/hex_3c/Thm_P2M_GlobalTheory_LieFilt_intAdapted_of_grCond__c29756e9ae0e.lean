-- Prove2me | Theorems.hex_fa.hex_3c.Thm_P2M_GlobalTheory_LieFilt_intAdapted_of_grCond__c29756e9ae0e
-- name    : P2M_GlobalTheory_LieFilt_intAdapted_of_grCond__c29756e9ae0e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:39.15278+00:00
-- url     : https://prove2.me/theorems/fa3c9a31-5072-5010-8db3-73761c90f007
-- title:
--   P2 M Global Theory Lie Filt int Adapted of gr Cond  c29756e9ae0e: P2 M Global Theory Lie Filt int Adapted of gr Cond  c29756e9ae0e
-- statement:
--   The P2 M Global Theory Lie Filt int Adapted of gr Cond  c29756e9ae0e construction uses the P2 M Global Theory Lie Filt int Adapted of gr Cond  c29756e9ae0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedOfGraded.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedOfGraded.lean#L138-L140

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedOfGraded
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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
open GlobalTheory GlobalTheory.LieFilt

theorem P2M_GlobalTheory_LieFilt_intAdapted_of_grCond__c29756e9ae0e : ∀ {K : Type} [NormedField K] [IsUltrametricDist K] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
    (P : Matrix (Fin g) κ K), Function.Bijective P.mulVec → GrCond bl P → IntAdapted bl P := by sorry

alias «GlobalTheory».«LieFilt».«intAdapted_of_grCond'» := P2M_GlobalTheory_LieFilt_intAdapted_of_grCond__c29756e9ae0e
