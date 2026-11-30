-- Prove2me | Theorems.hex_ed.hex_b4.Thm_APSCounting893_Main_sampled_resultant_rational_model
-- name    : APSCounting893.Main.sampled_resultant_rational_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:24:23.421524+00:00
-- url     : https://prove2.me/theorems/edb497ad-f0d9-5e2a-9486-60167149a0ce
-- title:
--   Rational model and coefficient representations of the actual sampled resultant
-- statement:
--   For every reduced rational circuit $I$ and integer sample tuple $\theta$, form its actual auxiliary resultant $R_{\mathbb Q}$ over the rationals and let $R_{\mathbb C}$ denote the mission's sampled resultant over the complex numbers. Then
--   $$R_{\mathbb C}=\iota(R_{\mathbb Q}),\qquad \iota:\mathbb Q\hookrightarrow\mathbb C.$$
--   For each exponent vector $e$, write the actual rational coefficient as $a_e/b_e$ in its ordinary rational numerator-denominator representation. Then
--   $$b_e>0,\qquad [X^e]R_{\mathbb C}=\frac{\iota(a_e)}{\iota(b_e)}.$$
--
--   The rational polynomial uses the same graph and line equations, prescribed homogenizing degrees, perturbation, separating form, actual homogeneous resultant and splitting of sampled scalar coordinates as the complex target. Thus rational coefficient computations refer to the mission's actual sampled resultant.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1), (4.4), (5.2)–(5.3), and Sections 6.1–6.3, actual rational sampled inputs and coefficient-bit computation. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The base-change identity follows from these polynomial constructions and the integer-coefficient normalized universal resultant.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampled_resultant_rational_model (I : ReducedCircuit) (theta : SampleTuple I) :
    MvPolynomial.map (algebraMap ℚ ℂ) (rationalSampledResultant I theta)=sampledResultant I theta ∧
      ∀ e : Fin 4 →₀ ℕ,
        0 < (rationalSampledRepresentation I theta e).2 ∧
        (sampledResultant I theta).coeff e=
          ((rationalSampledRepresentation I theta e).1 : ℂ)/
            ((rationalSampledRepresentation I theta e).2 : ℂ) := by sorry
