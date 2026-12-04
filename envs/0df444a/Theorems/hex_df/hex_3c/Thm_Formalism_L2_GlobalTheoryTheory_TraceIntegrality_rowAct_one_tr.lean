-- Prove2me | Theorems.hex_df.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_one_tr
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_one_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:51.099871+00:00
-- url     : https://prove2.me/theorems/df3c6947-472b-5840-93ff-55f3a71df33d
-- title:
--   Trace Integrality: row Act one tr
-- statement:
--   The Trace Integrality construction uses the row Act one tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L141-L146

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_one_tr (F : MvPolynomial (Fin n × Fin n) K) :
    Formalism.GradedWeylDivisibility.rowAct K (r := n) (n := n) ((1 : Matrix (Fin n) (Fin n) K))ᵀ F = F := by sorry
