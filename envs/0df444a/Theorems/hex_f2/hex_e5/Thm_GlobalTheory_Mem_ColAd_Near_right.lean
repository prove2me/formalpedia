-- Prove2me | Theorems.hex_f2.hex_e5.Thm_GlobalTheory_Mem_ColAd_Near_right
-- name    : GlobalTheory.Mem.ColAd.Near.right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:52.655536+00:00
-- url     : https://prove2.me/theorems/f2e57a51-ec0e-55c5-bafd-0e441214479b
-- title:
--   Near: right
-- statement:
--   The Near construction uses the right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L262-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean#L262-L269

import Mathlib
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_Col2_PtExist_mat_symm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open GlobalTheory.Mem.Col2.PtExist (mat mat_mulVec mat_symm_mul)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
variable [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (hc : CMData F E) {c : ℕ}

theorem GlobalTheory.Mem.ColAd.Near.right {x k : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} (h : Near c x p) (hk : k ∈ K1 hc n ST SG)
    (hQ : ∀ P ∈ Q, Sm Valued.v (dep P c) (locM P k⁻¹ - 1)) : Near c (x * k) p := by sorry
