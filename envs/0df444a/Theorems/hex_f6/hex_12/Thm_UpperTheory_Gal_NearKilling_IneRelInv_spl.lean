-- Prove2me | Theorems.hex_f6.hex_12.Thm_UpperTheory_Gal_NearKilling_IneRelInv_spl
-- name    : UpperTheory.Gal.NearKilling.IneRelInv.spl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:13.582345+00:00
-- url     : https://prove2.me/theorems/f612169f-9328-5d17-9ec2-25aecbec4f50
-- title:
--   Ine Rel Inv: spl
-- statement:
--   The Ine Rel Inv construction uses the spl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/SplInv.lean#L50-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/SplInv.lean#L50-L165

import Definitions.hex_19.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransfer
import Definitions.hex_5d.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_SplitOff
import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_39.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_SplInv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong UpperTheory.Gal.NearKilling

theorem UpperTheory.Gal.NearKilling.IneRelInv.spl {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {x y : WD h} (hr : IneRelInv x y)
    (u : WD h) (c : G E Ω → ℂ) (t : ℕ) (γ : G E Ω) (hγ : γ ∈ Ine (F := E) A)
    (hm : ((y.lpSum u).inePol γ).rootMultiplicity (c γ) ≤ t) (hs : UpperTheory.GalN.SplW c t (y.lpSum u)) :
    UpperTheory.GalN.SplW c t (x.lpSum u) := by sorry
