-- Prove2me | Theorems.hex_e0.hex_f0.Thm_GlobalTheory_CompanionTheory_TowerEx_core
-- name    : GlobalTheory.CompanionTheory.TowerEx.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:04.914248+00:00
-- url     : https://prove2.me/theorems/e0f05f5f-1044-5900-a41c-fda00ef1d1d0
-- title:
--   Tower Ex: core
-- statement:
--   The Tower Ex construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemSpanIffOfBijective.lean#L91-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemSpanIffOfBijective.lean#L91-L212

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx

theorem GlobalTheory.CompanionTheory.TowerEx.core {p : ℕ} (hp : p ≠ 0) {O R Λ : Type} [CommRing O] [CommRing R] [CommRing Λ] {a : O →+* R} {d : ℕ}
    {T : Fin d → Rˣ} (het : (MvPolynomial.eval₂Hom a fun k => (T k : R)).Etale)
    {π : Λ} {κf : O →+* Λ ⧸ Ideal.span {π}} (L : Lift a (fun k => (T k : R)) Λ (Ideal.span {π}) κf)
    (X : RootExt p L.D L.t) {S : Type} [CommRing S] {g : X.E →+* S}
    (hc : CrystallineSemistableComparison.D.IsCompl (algebraMap L.D X.E (L.i π)) g)
    {U : Type} [CommRing U] {J : Ideal U} (hJ : EtLift J)
    (aq : S →+* U ⧸ J) (hker : RingHom.ker aq = Ideal.span {g (algebraMap L.D X.E (L.i π))})
    (sh : S → U) (hsh : ∀ z, aq z = Ideal.Quotient.mk J (sh z))
    (oc : O →+* U) (hoc : ∀ o x, Ideal.Quotient.mk (Ideal.span {π}) x = κf o →
      aq (g (algebraMap L.D X.E (L.i x))) = Ideal.Quotient.mk J (oc o)) :
    ∃ (c : Fin d → ℕ → Sˣ) (gT : R →+* U), (∀ k m, c k (m + 1) ^ p = c k m) ∧ gT.comp a = oc ∧
      (∀ k, sh (c k 0) = gT (T k)) ∧
      ∀ (B : Type) [CommRing B] (o : Λ →+* B) (g' : R →+* B) (ρ : Fin d → ℕ → B), o π = 0 →
        (∀ o' x, Ideal.Quotient.mk (Ideal.span {π}) x = κf o' → g' (a o') = o x) →
        (∀ k, ρ k 0 = g' (T k)) → (∀ k m, ρ k (m + 1) ^ p = ρ k m) →
        ∃! f : S →+* B, f.comp ((g.comp (algebraMap L.D X.E)).comp L.i) = o ∧
          (∀ r z, sh z - gT r ∈ J → f z = g' r) ∧ ∀ k m, f (c k m) = ρ k m := by sorry
