_Independent review by Claude Sonnet (Anthropic), 3 December 2026, of Challenge.lean against the companion note. Written before the changes it prompted; the review notes in formalization.yaml say what was changed in response._

# Independent review: DilateRule (Challenge.lean vs paper/dilate_rule.tex and formalization.yaml)

Scope: statement fidelity only. Section numbering of the note was checked against the LaTeX counters
(Lemma 2.1 sign, 2.2 sym, Prop 2.3 Fourier, Lemma 2.4 yhat, Lemma 2.5 orth, Thm 2.6 dual form, Prop 2.7 mechanism,
Lemma 3.1 2-adic, 3.2 small boxes, 3.3 abs. conv., Cor 3.4 vanishing, Prop 3.6 second order, Section 6 formalization).
It agrees with the yaml. All 19 Challenge theorems appear in the note's Section 6 table, and no Challenge theorem lacks a
table entry.

## Results

| Note result | Challenge theorem(s) | Verdict | Comment |
|---|---|---|---|
| Lemma 2.1 sign form, `e(hn^2/2p) = (-1)^n psi(2^{-1}hn^2)`, h odd | `sign_form` | MATCH WITH A HARMLESS DIFFERENCE | h, n are naturals (note: integers). Extra `p != 2` is the standing assumption "p odd". The cast `((h*n^2 : ℕ) : ℂ)/(2*p)` is correct. |
| Lemma 2.1, "S(h) equals S(h mod p)" | `S_eq_gauss` | MATCH WITH A HARMLESS DIFFERENCE | Sum over `Icc 1 ((p-1)/2)` equals M for odd p. h natural and odd. `p != 2` is the standing assumption. |
| Lemma 2.2, `S(-a) = conj S(a)` | `S_neg` | MATCH | No hypothesis on p beyond prime (more general). |
| Lemma 2.2, `y(-a) = -y(a)` | `y_neg` | MATCH | |
| Lemma 2.2, odd moments vanish | `odd_moment` | MATCH | `k` odd, `j : Fin k -> ZMod p` arbitrary, sum over all `a : ZMod p`. This includes a=0, which contributes 0 (y(0)=0), so it agrees with the note's sum. |
| Prop 2.3 Fourier coefficients | `fourier_coeff` | MATCH WITH A HARMLESS DIFFERENCE | `chi^{-1}` is Mathlib's `MulChar` inverse, which equals the conjugate. `gaussSum chi^{-1} psi` is `sum chi^{-1}(x) psi(x)`, as in the note. The convention chi(0)=0 (also for the trivial character) is implicit in the note and consistent. `p != 2` is the standing assumption. I checked the proof sketch by hand. |
| Lemma 2.5 kernel, `sum_{a != 0} psi(a^{-1}Z) = p[Z=0] - 1` | `kernel` | MATCH | `if Z = 0 then p-1 else -1` is the same function. |
| Lemma 2.5 odd orthogonality | `odd_orth` | MATCH | Sum over all `MulChar (ZMod p) ℂ` of `(1-chi(-1))/2 * chi(t)`. t=0 gives 0 on both sides. |
| Thm 2.6 with B = {b}, w = 1 | `dual_kernel` | MATCH WITH A HARMLESS DIFFERENCE | This is the one-frequency special case, not stated separately in the note. Hypotheses `a != 0`, `b != 0` in ZMod p are the note's "a != 0" and "b prime to p". `(chi^{-1} b)^2` is `\bar chi(b)^2`. The "sum over odd chi" is the sum over all chi weighted by `oddProj`. I re-derived the right side: `rho(+-X_b) = rho(+-1) rho(2a)`, and the factor `(p-1)/2` is correct. |
| Thm 2.6 truncated dual form | `dual_form` | MATCH WITH A HARMLESS DIFFERENCE | The note has B a finite set of integers prime to p. Lean has `B : Finset ℕ` with `(b : ZMod p) != 0` and `w : ℕ -> ℂ`. This is harmless: the use in the note has B = odd b <= Y < p, positive. A negative b can be replaced by -b, which has the same b^2, by merging weights. The yaml `fidelity` text says "integers", which is slightly loose (see notes). |
| Prop 2.7 dilate mechanism | `dilate_mechanism` | MATCH | `k` even, `j, b, s : Fin k -> ZMod p` arbitrary, as in the note ("any j_i, b_i, s_i in Z/p"). `hp2` is the standing assumption. Cases with some `j_i = 0` give 0 = 0 (rho(0)=0 on both sides), and k=0 gives p-1 on both sides, so the statement is true in the generality stated. |
| Lemma 3.1 2-adic constraint | `two_adic` | MATCH WITH A HARMLESS DIFFERENCE | Lean has j_i, b_i in ℤ odd (possibly negative j_i); the note has positive j. The statement is more general and still true (the mod-4 class is read from `j i % 4`). Both conclusions, `sum s_i j_i = 0 mod 8` and `k - 2c + 2n(s) = 0 mod 4`, are present with c, n(s) as `Finset.card` filters. The "for even k, n(s) = c + k/2 mod 2" rephrasing is not separately stated (immediate consequence). |
| Lemma 3.2 small boxes | `small_coincidence` | MATCH | `N = sum s_i b_i^2 prod_{l != i} j_l`, `|N| < p`, `(j_i : ZMod p) != 0`. The iff between the ZMod p equation and the ℚ equation is exactly the note's. |
| Cor 3.4(1), vanishing criterion | `coinc_eq_zero` | MATCH WITH A HARMLESS DIFFERENCE | `0 < k` is needed (for k=0 the coinc sum is 1) and the note has k >= 2 implicitly. The conclusion is `coinc j s Y = 0` for all sign vectors s and all Y, which is the note's "C_s(j;Y)=0 for all s and Y". The trailing "so c(j)=0" is not formal: c is not defined in Challenge.lean (see notes). |
| Cor 3.4(2), c(1,1,1,q)=0, q = 5 mod 8 | `coinc_one_one_one` | MATCH WITH A HARMLESS DIFFERENCE | `coinc ![1,1,1,q] s Y = 0` for all s and Y, for `q % 8 = 5`. Same remark about c. |
| Prop 3.6, j = (1,j) nonsquare | `coinc_two_nonsquare` | MATCH WITH A HARMLESS DIFFERENCE | Lean drops the oddness of j and states it for any natural non-square j (true, stronger). It covers all sign vectors in `Fin 2` and all Y. |
| Prop 3.6, j = m^2, coincidences are b2 = m b1 | `coinc_two_square` | MATCH WITH A HARMLESS DIFFERENCE | Lean states only the rational equation `b1^2/1 - b2^2/(m^2) = 0 <-> b2 = m*b1` for naturals, i.e. the s=(1,-1) equation (s=(-1,1) is its negative, the same zero set). It does not mention `coinc`, so the link "the coincidence sum of `![1,m^2]` is the sum over b2 = m b1" is not formal. The note's wording "the coincidences are b2 = m b1" is matched. |
| Prop 3.6, `sum_{b odd} b^{-2} = pi^2/8` | `hasSum_odd_inv_sq` | MATCH | `HasSum` over ℕ of `if Odd b then 1/b^2 else 0`. |
| Prop 3.6, constant `(2/pi^2) sum chi_4(b)chi_4(mb)/(b mb) = chi_4(m)/(4m)` | `second_order` | MATCH WITH A HARMLESS DIFFERENCE | m odd natural (so positive). The summand is `2/pi^2 * (chi4(b) chi4(m b) / (b * (m b)))` on odd b, and the target is `chi4(m)/(4m)` in ℝ. The arithmetic agrees: `chi4(b) chi4(mb) = chi4(m)` for odd b, `(2/pi^2)(chi4(m)/m)(pi^2/8) = chi4(m)/(4m)`. The note states it for the odd m of j = m^2. |

## Definitions checked

| Definition | Verdict | Comment |
|---|---|---|
| `psi := ZMod.stdAddChar` | MATCH | `psi(x) = e(x/p)`. |
| `S p a = sum_{n in Icc 1 ((p-1)/2)} (-1)^n psi(2^{-1} a n^2)` | MATCH | Range 1..M for odd p, exponent `n : ℕ`, `2^{-1}` the inverse in ZMod p. For p=2 it degenerates, but all uses assume odd p, except `S_neg`, `y_neg` and `odd_moment`, which are true anyway. |
| `y p a = (S p a).im / sqrt p` | MATCH | |
| `H p eta = sum_{n=1}^{(p-1)/2} (-1)^n eta(n)` | MATCH | Same range and sign. |
| `rho p = quadraticChar (ZMod p)` composed with `Int.castRingHom ℂ` | MATCH | Legendre symbol, value 0 at 0 (MulChar convention). Matches the note's `rho = (./p)` for odd p. |
| `oddProj chi = (1 - chi(-1))/2` | MATCH | 1 for odd chi, 0 for even chi. |
| `coinc j s Y` | MATCH | Sum over `piFinset` of odd `b_i` in `Icc 1 Y`. The indicator is the ℚ equation `sum s_i b_i^2/j_i = 0` (cast order `(s*b^2)/j` is right). The summand is `prod chi4(b_i)/b_i` in ℝ with `ZMod.chi4` (the nontrivial character mod 4, i.e. chi_{-4}). This is the note's `C_s(j;Y)`. For the j_i=0 degenerate case division by 0 is 0 in Lean, but every theorem has `Odd (j i)` or the explicit `![1,...]` tuples. |
| Gauss sum: Mathlib `gaussSum chi psi = sum chi(x) psi(x)` | MATCH | Same as the note's `tau(chi)`. |

## Other checks

- Challenge theorem corresponding to nothing in the note: none. `dual_kernel` and `coinc_two_square` are special or auxiliary cases of Thm 2.6 and Prop 3.6, and both are listed in Section 6.
- Result the yaml says is formalized with no Challenge theorem: none. Every `alignment` entry maps to an existing theorem, with 19 entries for 19 theorems.
- The yaml `not formalized` list (Lemma 2.4, Lemmas 3.3 and 4.1, FJK, Cor 3.4(3), assembly of Thm 1.1 and Cors 1.2, 1.3) is consistent with the Section 6 list in the note and with Challenge.lean.

## Notes (none is a discrepancy in the Lean statements)

1. Cor 3.4(1) and (2): the note's conclusion "so c(j) = 0" is stated for the limit constant c, which is not defined in Challenge.lean. The Lean statements give `coinc = 0` for every s and Y. The step from this to c = 0 (limit and the finite sum over s) is trivial but not formal. The yaml lists Cor 3.4(1) and (2) as formalized without that caveat.
2. yaml `fidelity.divergences` says "the identification with the coincidence sums is coinc_two_nonsquare and coinc_two_square". Only `coinc_two_nonsquare` mentions `coinc`. `coinc_two_square` is a statement about the rational equation, and no theorem expresses the coincidence sum of `![1,m^2]` in terms of the series in `second_order`. This is a mild overstatement (the note's own "Not formalized" list does say the assembly is not formalized).
3. yaml says B is a finite set of integers, whereas Lean has `Finset ℕ`. Harmless (see above) but imprecise. The yaml also writes "ZMod.chi_4" for `ZMod.χ₄`.
4. The yaml description says the dilate mechanism enters "averaged products"; the Lean lemma is the unaveraged `a`-sum identity, which is what the note's Prop 2.7 states. The wording is loose, not wrong.
5. Several Lean statements carry `p != 2` (the note's standing assumption that p is odd) or are slightly more general than the note (no oddness of j, negative j allowed). None of these weakens a claim.

Discrepancies found: 0.

SIGN-OFF: APPROVED WITH NOTES, every formalized statement matches the note up to harmless generalizations or standing assumptions, with minor yaml overstatements about c(j) and the coincidence-sum identification for j = m^2.
