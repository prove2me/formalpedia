-- Prove2me | Theorems.hex_f6.hex_3f.Thm_Formalism_ExponentWindows_G_BR_core_mp
-- name    : Formalism.ExponentWindows.G.BR.core_mp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:34:26.031689+00:00
-- url     : https://prove2.me/theorems/f63f34d7-0103-5186-838b-d72ef645aaed
-- title:
--   BR: core mp
-- statement:
--   The BR construction uses the core mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L364-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean#L364-L419

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
variable {lam} {ρ}

theorem Formalism.ExponentWindows.G.BR.core_mp (hϖ : Irreducible ϖ) (hI : LinearIndependent LL lam)
    (hS : Submodule.span LL (Set.range lam) = ⊤) {W : Submodule LL D}
    {U : Submodule O (Fin r → O)}
    (hU : ∀ v : Fin r → O, v ∈ U ↔ ∑ k, algebraMap O LL (v k) • lam k ∈ W)
    (hρ : ∀ a : O, ρ (PowerSeries.C a) = PowerSeries.C (algebraMap LL Ks (algebraMap O LL a)))
    {p : PowerSeries O}
    (hC : ∀ (k : ℕ) (a : PowerSeries O), PowerSeries.X ^ k ∣ ρ a →
      ∃ (N : ℕ) (z : PowerSeries O), PowerSeries.C (ϖ ^ N) * a = p ^ k * z)
    (m m' : ℕ) (y : Fin r → PowerSeries O) (h : FA LL lam ρ y ∈ Xi Ks (St m m' W)) :
    ∃ (N : ℕ) (c z : Fin r → PowerSeries O), c ∈ ext U ∧
      PowerSeries.C (ϖ ^ N) • y = p ^ m • c + p ^ m' • z := by sorry
