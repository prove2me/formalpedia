-- Prove2me | Theorems.hex_df.hex_45.Thm_GlobalTheory_HeightCounting_exists_nAut_wdTie
-- name    : GlobalTheory.HeightCounting.exists_nAut_wdTie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:11.035805+00:00
-- url     : https://prove2.me/theorems/df45caf3-f1c9-52b8-955d-d55071cd29fd
-- title:
--   Height Counting: exists n Aut wd Tie
-- statement:
--   The Height Counting construction uses the exists n Aut wd Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LpUnrNegOneSpec.lean#L186-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LpUnrNegOneSpec.lean#L186-L199

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.HeightCounting.exists_nAut_wdTie (N : NData R H what₂) (hE : IsEmpty N.Loc) (pl : ∀ k, N.PlG k → PlE H)
    (h1 : ∀ k v, pl k v ∈ placesOver H.E (H.g k)) (h2 : ∀ k, Function.Injective (pl k))
    (h3 : ∀ k v v', ¬ IsConjPl H (pl k v) (pl k v'))
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (t : ∀ k, N.PlG k → G H.E N.Om) :
    ∃ (A : NAut N) (T : GlobalTheory.RowTie.WDTie N A), A.plGw = pl ∧ ∀ k v (a : A.LP (A.plGw k v)),
      haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
      A.items₂ k (A.plGw k v) a = WD.lab (τ k) (t k v) (T.e _ a) := by sorry
