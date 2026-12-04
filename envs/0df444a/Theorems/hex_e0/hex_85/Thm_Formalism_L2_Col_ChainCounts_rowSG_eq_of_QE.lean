-- Prove2me | Theorems.hex_e0.hex_85.Thm_Formalism_L2_Col_ChainCounts_rowSG_eq_of_QE
-- name    : Formalism.L2.Col.ChainCounts.rowSG_eq_of_QE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:19:14.555889+00:00
-- url     : https://prove2.me/theorems/e0855e24-de26-5bcd-87dd-bd6fe45f0638
-- title:
--   Chain Counts: row SG eq of QE
-- statement:
--   The Chain Counts construction uses the row SG eq of QE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L401-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L401-L403

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))

theorem Formalism.L2.Col.ChainCounts.rowSG_eq_of_QE (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) : rowSG Pr sel mu = Pr.vGs := by sorry
