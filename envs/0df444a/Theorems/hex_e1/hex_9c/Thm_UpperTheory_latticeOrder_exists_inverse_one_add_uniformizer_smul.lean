-- Prove2me | Theorems.hex_e1.hex_9c.Thm_UpperTheory_latticeOrder_exists_inverse_one_add_uniformizer_smul
-- name    : UpperTheory.latticeOrder_exists_inverse_one_add_uniformizer_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:32:06.229877+00:00
-- url     : https://prove2.me/theorems/e19c6b3f-47d7-563f-b846-77c86c92b16b
-- title:
--   Upper Theory: lattice Order exists inverse one add uniformizer smul
-- statement:
--   The Upper Theory construction uses the lattice Order exists inverse one add uniformizer smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/LatticeOrderExistsInverseOneAddUniformizerSmul.lean#L194-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/LatticeOrderExistsInverseOneAddUniformizerSmul.lean#L194-L241

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_30.hex_c0.Def_Development_AutomorphicArithmetic_AdelicQuotients_LatticeOrderExistsInverseOneAddUniformizerSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
noncomputable section
open UpperTheory.AdelicOrderPrincipalUnitInverse

theorem UpperTheory.latticeOrder_exists_inverse_one_add_uniformizer_smul :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (X : Spc F E n) (v : Pl F) (b c : Matrix (Fin n) (Fin n) (AE F E)), IsFr X v b c → ∀ ϖ : Fv F v, ϖ ∈ v.adicCompletionIntegers F → Valued.v ϖ < 1 → ∀ p ∈ abelian₂ (E := E) v b c, ∃ q ∈ abelian₂ (E := E) v b c, (eM v n + sg v ϖ • p) * q = eM v n := by sorry
