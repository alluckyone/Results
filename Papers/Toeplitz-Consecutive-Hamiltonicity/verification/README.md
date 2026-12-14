# Reproduction and statement audit

This supplement accompanies the revised manuscript *Hamiltonicity of Toeplitz Graphs with Consecutive Distances*. The manuscript is a public preprint, not a peer-reviewed publication.

## Lean 4.19.0

Run `cd lean && bash verify.sh` with Lean 4.19.0 and Python 3. See the Lean README for the module map. The script clean-builds the classification, threshold claims, and added model audit. The original 16 proof modules are unchanged; the 17th is a separate statement check.

The audit compares two definitions. The main proof uses symmetric additive equalities and a recursive route that checks closure. The audit uses the absolute difference of signed integers and checks consecutive pairs in a list with its first element explicitly appended. It proves that the definitions agree. In both models the labels are used exactly once; closure is adjacency of the last and first entries, not arithmetic modulo the graph order.

- `Toeplitz.manuscript_model_iff` matches the zero-based graph and the simple-cycle convention.
- `Toeplitz.original_circle_result` covers the original one-based puzzle, without a lower bound on n in its premise. The permissible orders are n=5 or n≥10. Labels 1 through n correspond to 0 through n−1 by subtracting one; n<3 cannot give a solution under the original difference rule either.
- The quotient-remainder classification covers all natural n and every a≥2, including the central exception only when a≥3. The separate a=1 result covers the remaining positive a. The three conductor statements assert both the all-orders threshold and its minimality.

The proofs do not certify priority or an external referee's judgment.

## Python 3

Run `python3 consecutive_complete.py --max-a 35 --extra`. The code implements the same rank filling as the revised proof. It checks both the boundary reflection and the final spanning cycle, as well as the arithmetic obstruction certificates. The recorded run is in `python-verification.txt`.

For a single example: `python3 consecutive_complete.py --a 8 --n 147`.
