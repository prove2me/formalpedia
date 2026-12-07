-- Prove2me | Theorems.hex_f4.hex_36.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_int_cT
-- name    : GlobalTheory.UsideLeaf.hermitian_local_global_existence.int_cT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:15:53.050701+00:00
-- url     : https://prove2.me/theorems/f436af26-cfc1-548a-af86-1c20c4d24d56
-- title:
--   hermitian local global existence: int c T
-- statement:
--   The hermitian local global existence construction uses the int c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianLocalGlobalExistence.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/HermitianLocalGlobalExistence.lean#L58-L64

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_7a.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_LatticeStep
import Definitions.hex_f6.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_NormStep
import Definitions.hex_69.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianLocalGlobalExistence
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UsideLeaf GlobalTheory.UsideLeaf.hermitian_local_global_existence
variable {A : Type} [CommRing A]

theorem GlobalTheory.UsideLeaf.hermitian_local_global_existence.int_cT {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] (σ : K →+* K)
    (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : ∀ i j, M i j ∈ intL K) : ∀ i j, cT σ M i j ∈ intL K := by sorry
