-- Prove2me | Theorems.hex_dd.hex_45.Thm_PositivityTheory_Rg_Rs_PAscAll_regInt_of_le
-- name    : PositivityTheory.Rg.Rs.PAscAll.regInt_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:14.334505+00:00
-- url     : https://prove2.me/theorems/dd454417-fdde-5880-92f1-2270c668da43
-- title:
--   PAsc All: reg Int of le
-- statement:
--   The PAsc All construction uses the reg Int of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PAscAll.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PAscAll.lean#L14-L20

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_07.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PAscAll
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.PAscAll.regInt_of_le {n : ℕ} {V : Submodule ℂ (Sm E n)} {τ : E →+* ℂ} {m m₁ : Multiset ℂ} {z : ℂ}
    (hnd : m.Nodup) (hint : ∀ x ∈ m, ∀ y ∈ m, ∃ k : ℤ, x - y = k) (hle : m₁.map (· + z) ≤ m)
    (h : HasInfCharGL V τ m₁) : RegInt V τ := by sorry
