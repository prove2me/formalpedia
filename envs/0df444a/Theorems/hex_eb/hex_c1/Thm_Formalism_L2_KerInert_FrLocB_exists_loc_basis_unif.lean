-- Prove2me | Theorems.hex_eb.hex_c1.Thm_Formalism_L2_KerInert_FrLocB_exists_loc_basis_unif
-- name    : Formalism.L2.KerInert.FrLocB.exists_loc_basis_unif
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:35.136601+00:00
-- url     : https://prove2.me/theorems/ebc1499a-9711-54af-9e52-cdb075b0df1b
-- title:
--   Fr Loc B: exists loc basis unif
-- statement:
--   The Fr Loc B construction uses the exists loc basis unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L160-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L160-L168

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime

theorem Formalism.L2.KerInert.FrLocB.exists_loc_basis_unif {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) [hp : Fact p.Prime]
    (A : AddSubgroup V) (hfg : A.FG) (hO : ∀ (c : 𝓞 K) (y : V), y ∈ A → ((c : K)) • y ∈ A) :
    ∃ (n : ℕ) (b : Fin n → V), LinearIndependent K b ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • b i ∈ A) ∧
      ∃ S : ℕ, Nat.Coprime S p ∧ ∀ y ∈ A, ∃ c : Fin n → 𝓞 K, (S : K) • y = ∑ i, ((c i : K)) • b i := by sorry
