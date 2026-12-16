-- Prove2me | Theorems.hex_f5.hex_97.Thm_GlobalTheory_T_mumfordBundleIso_of_same_appellHumbert_form
-- name    : GlobalTheory.T.mumfordBundleIso_of_same_appellHumbert_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:21.132343+00:00
-- url     : https://prove2.me/theorems/f5979a01-ca73-5aaf-8d48-7be39cbf4d43
-- title:
--   T: mumford Bundle Iso of same appell Humbert form
-- statement:
--   The T construction uses the mumford Bundle Iso of same appell Humbert form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoOfSameAppellHumbertFormStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoOfSameAppellHumbertFormStatement.lean#L10-L14

import Mathlib
import Definitions.hex_de.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOfSameAppellHumbertForm
import Mathlib
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_10.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOfSameAppellHumbertFormStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mumfordBundleIso_of_same_appellHumbert_form : ∀ (g : ℕ) (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → IsProjOver A.hom →
    ∀ (M M' : LB A.left) (u : HolUnif A M g) (u' : HolUnif A M' g) (Hm : Matrix (Fin g) (Fin g) ℂ)
      (χ : u.Λ → ℂ) (χ' : u'.Λ → ℂ), M.IsLB → M'.IsLB → u'.ex = u.ex →
    GlobalTheory.TorusRM.IsFactorAH u Hm χ → GlobalTheory.TorusRM.IsFactorAH u' Hm χ' → LBIso (abelian₂ A M) (abelian₂ A M') := by sorry
