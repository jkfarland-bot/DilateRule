module

public import DilateRule

public section

/-!
# Proved solution

Every statement of `Challenge.lean` is proved, with the same name and type, in the development `DilateRule/` that this
module imports: `DilateRule/Basic.lean` (the sign form, conjugation, odd moments, the Fourier coefficients),
`DilateRule/Dual.lean` (orthogonality, the truncated dual form, the dilate mechanism), `DilateRule/TwoAdic.lean` (the
2-adic constraint and small boxes) and `DilateRule/Coincidence.lean` (vanishing criteria and the second-order
constants). The definitions are those of `DilateRule/Defs.lean`, compared by Comparator with the copies in
`Challenge.lean` through the theorems listed in comparator.json whose statements use them.
-/
