-- Prove2me | Theorems.hex_e0.hex_5b.Thm_APSCounting893_Main_native_sampled_degree_metadata
-- name    : APSCounting893.Main.native_sampled_degree_metadata
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:33:09.253393+00:00
-- url     : https://prove2.me/theorems/e05b7e29-09be-5e9e-95b1-e74268274d15
-- title:
--   Actual sampled-input dimensions and homogenizing degrees from polynomial-time machines
-- statement:
--   There are total ordinary polynomial-time machines for an input dimension $n$, a common binary bound $D$ and the individual homogeneous degrees $d_i$ on sampled circuit input words. For every reduced circuit $I$ and integer sample tuple $\theta$, on the exact word $x=\operatorname{encodeSample}(I,\theta)$ they satisfy
--   $$n(x)=n_I,\qquad D(x)=2^{g+1},$$
--   where $g$ is the gate count. Every graph or line degree is the mission's prescribed homogenizing degree, and the last separating-form degree is two:
--   $$d_i(x)=\operatorname{homogenizingDegrees}_I(i),\qquad d_N(x)=2,\qquad N=2n_I+1.$$
--   The actual encoded word also satisfies
--   $$N+1\le|x|.$$
--
--   Thus the dimension and degree parameters supplied to the resultant evaluator are computed from the actual sampled input. The input-length bound validates its finite coordinate loops, while the common bound has a polynomial-length binary representation.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15, binary formal-degree metadata; Section 6.1, printed p. 24, the prescribed homogenizing degrees chosen before sampling; Equation (5.2), printed p. 21, degree-two additional form. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Input-length bounds use the mission-specified explicit gate/output lists and signed sample-coordinate encoding.

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_sampled_degree_metadata :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I),
        let x:=encodeSample I theta
        n x=I.n ∧ bound x=2^(I.C.gates.length+1) ∧
        I.n+(I.n+1)+1 ≤ x.length ∧
        (∀ k : Fin (I.n+(I.n+1)),degree (x,k.val)=I.homogenizingDegrees k) ∧
        degree (x,I.n+(I.n+1))=2 := by sorry
