-- Prove2me | Theorems.hex_3f.hex_99.Thm_Erdos390_Full_FixedFiniteMixtureSignedSquarefree_exists_boxIndependent_fixedFiniteMixture_signed_profiles_of_pos
-- name    : Erdos390.Full.FixedFiniteMixtureSignedSquarefree.exists_boxIndependent_fixedFiniteMixture_signed_profiles_of_pos
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:53:26.823212+00:00
-- url     : https://prove2.me/theorems/3f990536-59f9-4f4e-a73e-4641c993bccd
-- title:
--   Uniform signed marked profiles for fixed finite tilted cells
-- statement:
--   For a divisor $D$, let $M_n(D)$ denote the common paper divisibility main term; write $w_{p,r}=(r+1)/p^r$ and $w_{p,q,r,s}=w_{p,r}w_{q,s}$. Fix a finite family of head patterns $H_c$ and positive endpoints $0<A_c<C_c\le C_{\max}$. For every cutoff $W>1$ containing all head primes and every box size $B\ge0$, there exist a nonnegative sequence $E_n$ and threshold $N_0$ with $E_n\to0$ and $E_n\log\log n\to0$. For every $n\ge N_0$ and every valuation tilt with $|\eta_p|\le B$ on the moving prime band, the structured cells with these endpoints and smoothness cutoff $y_{\mathbb N}(n)$ are nonempty. Each of their tilted laws $\mu_c$, interpreted under the common upper value bound, satisfies
--   $$|\mathbb E_{\mu_c}1_{p^rq^s\mid m}-M_n(p^rq^s)|\le E_n w_{p,q,r,s},\qquad |\mathbb E_{\mu_c}1_{p\mid m}-M_n(p)|\le2E_n/p,$$
--   for distinct moving-band primes $p,q$ and all natural exponents $r,s$ with $p^rq^s\le y_{\mathbb N}(n)^4$. The error is chosen before the tilt and is common to the entire finite family. The moving prime band is $\{p\text{ prime}:W<p\le\lfloor n^{2/9}\rfloor\}$.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/Full/FixedFiniteMixtureSignedSquarefree.lean#L35-L327

import Definitions.hex_57.hex_31.Def_erdos390_remaining_analytic_propositions_001
import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound
import Definitions.hex_9b.hex_d3.Def_erdos390_analytic_foundations_004

universe u_1

theorem Erdos390.Full.FixedFiniteMixtureSignedSquarefree.exists_boxIndependent_fixedFiniteMixture_signed_profiles_of_pos : Erdos390.RemainingAnalyticGoal001_003.{u_1} := by sorry
