-- Prove2me | Theorems.hex_f8.hex_65.Thm_OAI_Problem313_BiasedFourier_coeff_restricted_coeff_subtype
-- name    : OAI.Problem313.BiasedFourier.coeff_restricted_coeff_subtype
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:24:24.466001+00:00
-- url     : https://prove2.me/theorems/f8652089-dd03-436e-b5ce-11c29000ec8b
-- title:
--   Fourier coefficients of restrictions on a coordinate split
-- statement:
--   Let $\iota$ be finite, $0<p<1$, and let $\hat g(S)=\sum_xw_p(x)g(x)\chi_S(x)$ be the $p$-biased Fourier coefficients, where $\chi_S(x)=\prod_{i\in S}([x_i]-p)/\sqrt{p(1-p)}$. Let $P$ split $\iota$ into free and exterior coordinates, and for an exterior configuration $y$ let $f_y$ be the restriction of $f$. For a free support $A$ and an exterior support $D$,
--   $$
--   \widehat{\Bigl(y\mapsto\widehat{f_y}(A)\Bigr)}(D)=\hat f(A\sqcup D) .
--   $$
--
--   The exterior Fourier transform of a conditional coefficient is the full coefficient on the combined support.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/RestrictionMassSubtype.lean#L31-L49

import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier
universe u
open scoped BigOperators
variable {ι : Type u} [Fintype ι] (P : ι → Prop) [DecidablePred P]

theorem OAI.Problem313.BiasedFourier.coeff_restricted_coeff_subtype (p : ℝ) (f : (ι → Bool) → ℝ)
    (A : Finset {i // P i}) (D : Finset {i // ¬P i}) :
    coeff p (fun y => coeff p (restrictCube P f y) A) D =
      coeff p f (subtypeSupport P A D) := by sorry
