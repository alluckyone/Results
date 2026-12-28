"""Bounded memoization of exact steps; no change to predicates."""
import functools
import frontier as hf
# Replace unbounded single-state caches while retaining exact underlying step functions.
hf.ham_step=functools.lru_cache(maxsize=80000)(hf.ham_step.__wrapped__)
hf.f2_step=functools.lru_cache(maxsize=80000)(hf.f2_step.__wrapped__)

@functools.lru_cache(maxsize=25000)
def next_set(kind,S,h,wr,hn):
    step=hf.ham_step if kind=='H' else hf.f2_step
    return frozenset(t for s in S for t in step(s,h,wr,hn))

