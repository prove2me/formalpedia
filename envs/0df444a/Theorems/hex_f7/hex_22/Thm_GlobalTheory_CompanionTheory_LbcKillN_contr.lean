-- Prove2me | Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_LbcKillN_contr
-- name    : GlobalTheory.CompanionTheory.LbcKillN.contr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:35.361711+00:00
-- url     : https://prove2.me/theorems/f722d614-077a-5ac3-81a7-047416f7be4e
-- title:
--   Lbc Kill N: contr
-- statement:
--   The Lbc Kill N construction uses the contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L52-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L52-L74

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {G : Type} [Group G]
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}

theorem GlobalTheory.CompanionTheory.LbcKillN.contr (hmN : Jm ≤ Nl) (htT : Jt ≤ T) (hpN : Jp ≤ Nu)
    (huniq : ∀ a ∈ Nl, ∀ a' ∈ Nl, ∀ b ∈ T, ∀ b' ∈ T, ∀ c ∈ Nu, ∀ c' ∈ Nu,
      a * b * c = a' * b' * c' → a = a' ∧ b = b' ∧ c = c')
    {c : G} {f : G → G} (hf : ∀ w ∈ Jp, f w ∈ Jp ∧ ∃ τ ∈ Jt, ∃ a ∈ Jm, c * w = f w * τ * a)
    {V : Subgroup G} (hV : Fil Jm Jt Jp V) {w w' : G} (hw : w ∈ Jp) (hw' : w' ∈ Jp) (h : w⁻¹ * w' ∈ V) :
    (f w)⁻¹ * f w' ∈ V := by sorry
