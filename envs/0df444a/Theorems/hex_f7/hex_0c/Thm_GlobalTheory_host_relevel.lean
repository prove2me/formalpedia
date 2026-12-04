-- Prove2me | Theorems.hex_f7.hex_0c.Thm_GlobalTheory_host_relevel
-- name    : GlobalTheory.host_relevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:54:13.403717+00:00
-- url     : https://prove2.me/theorems/f70cde89-8a26-5587-b0ff-cd03cba4c572
-- title:
--   Global Theory: host relevel
-- statement:
--   The Global Theory construction uses the host relevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelevelCoprimeOfModOne.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelevelCoprimeOfModOne.lean#L10-L19

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.host_relevel : ∀ (R : Ranks) (H : Host R), H.ccK = ⊤ → ∀ (g : Fin 2 → ℕ) (p p' : ℕ) (S : Finset ℕ), (∀ i, (g i).Prime) → g 0 ≠ g 1 → p.Prime → p'.Prime → p ≠ p' → p % 15 = 1 → p' % 15 = 1 → (∀ i, p ≠ g i ∧ p' ≠ g i) → (∀ x ∈ insert (g 0) (insert (g 1) (insert p (insert p' S))), Nat.Coprime x H.QS) → ∃ (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (lv : Finset ℕ) (hl : ∀ i, g i ∈ lv) (hp : p.Prime) (hp' : p'.Prime) (hpp : p ≠ p') (hpl : p ∈ lv ∧ p' ∈ lv) (hm : p % 15 = 1 ∧ p' % 15 = 1) (hpg : ∀ i, p ≠ g i ∧ p' ≠ g i) (hc : ∀ x ∈ insert 2 (insert 3 (insert 5 (insert H.q (insert H.d lv)))), Nat.Coprime (Ideal.absNorm H.ccK) x) (hcs : ∀ x ∈ lv, Nat.Coprime x H.QS), lv = insert (g 0) (insert (g 1) (insert p (insert p' S))) ∧ ∃ H' : Host R, H' = { H with levelPrimes := lv, g := g, g_prime := hg, g_ne := hne, g_level := hl, pde := p, pde' := p', pde_prime := hp, pde'_prime := hp', pde_ne := hpp, pde_level := hpl, pde_mod := hm, pde_ne_g := hpg, ccK_coprime := hc, level_coprimeS := hcs } := by sorry
