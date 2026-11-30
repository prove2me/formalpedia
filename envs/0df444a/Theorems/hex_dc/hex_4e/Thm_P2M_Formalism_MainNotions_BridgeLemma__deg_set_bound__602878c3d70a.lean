-- Prove2me | Theorems.hex_dc.hex_4e.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound__602878c3d70a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound__602878c3d70a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:48.026357+00:00
-- url     : https://prove2.me/theorems/dc4ef044-13c5-5349-bc6b-c55011eeee4f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg set bound  602878c3d70a: P2 M Formalism Main Notions Bridge Lemma  deg set bound  602878c3d70a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg set bound  602878c3d70a construction uses the P2 M Formalism Main Notions Bridge Lemma  deg set bound  602878c3d70a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L107-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L107-L125

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound__602878c3d70a {N : ℕ} {μ : Fin N → ℝ} (hμ : IsHCParam μ) (I : Finset (Fin N)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (h' : IsHCParam (μ + s • epsI I)) :
    ((N : ℝ) ^ I.card)⁻¹ ≤ fdegHC (μ + s • epsI I) / fdegHC μ ∧ fdegHC (μ + s • epsI I) / fdegHC μ ≤ (N : ℝ) ^ I.card := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_set_bound'» := P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound__602878c3d70a
