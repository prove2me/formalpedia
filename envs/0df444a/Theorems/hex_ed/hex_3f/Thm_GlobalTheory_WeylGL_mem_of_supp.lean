-- Prove2me | Theorems.hex_ed.hex_3f.Thm_GlobalTheory_WeylGL_mem_of_supp
-- name    : GlobalTheory.WeylGL.mem_of_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:42.559859+00:00
-- url     : https://prove2.me/theorems/ed3f59b9-38ec-5f51-a79f-8cbe58cb1d65
-- title:
--   Weyl GL: mem of supp
-- statement:
--   The Weyl GL construction uses the mem of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L63-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L63-L91

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.WeylGL.mem_of_supp (A : Submodule ℂ (G → ℂ)) {h : G → ℂ} (hh : h ∈ Hecke ℂ K)
    (hs : ∀ g, h g ≠ 0 → dosetInd ℂ K g ∈ A) : h ∈ A := by sorry
