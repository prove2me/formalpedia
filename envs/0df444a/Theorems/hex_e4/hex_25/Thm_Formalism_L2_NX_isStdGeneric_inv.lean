-- Prove2me | Theorems.hex_e4.hex_25.Thm_Formalism_L2_NX_isStdGeneric_inv
-- name    : Formalism.L2.NX.isStdGeneric_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:44.37228+00:00
-- url     : https://prove2.me/theorems/e4258c9d-f47a-5037-b27e-d44448dfe3aa
-- title:
--   NX: is Std Generic inv
-- statement:
--   The NX construction uses the is Std Generic inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L307-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L307-L312

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt

theorem Formalism.L2.NX.isStdGeneric_inv {ι : Type} [Fintype ι] {p : ι → ℕ} {r : ℕ} {K : Type} [Field K] {S : Subgroup (GProd p r)}
    (ψ ψ' : S →* Kˣ) (h : ∀ u, ψ' u = (ψ u)⁻¹) (hg : IsStdGeneric p r ψ) : IsStdGeneric p r ψ' := by sorry
