# Convenience targets mirroring the CI gate (.github/workflows/build.yml).

.PHONY: build audit test lint ci clean

build:
	lake build

# Re-run the root `#print axioms` audit lines.
audit:
	lake env lean CausalMohawkBridge.lean

# The correspondence module's `#eval main` runs during `lake build`; this is an
# explicit alias so `make test` is not a no-op.
test: build

lint:
	python3 scripts/lint_vacuous_claims.py

# Regenerate the Multi-Krum correspondence vectors from Lean, diff against the
# committed JSON, and sync all nine multiKrum.* keys against the vendored
# upstream fixture (out-of-scope RDP keys are excluded by prefix).
vectors:
	python3 scripts/check_correspondence_vectors.py --check
	python3 scripts/check_correspondence_vectors.py --compare-upstream upstream/correspondence_vectors.json --prefix multiKrum. --strict
	python3 scripts/check_correspondence_vectors.py --compare-upstream upstream/chernoff_lorentz_vectors.json --prefix chernoff. --prefix lorentz. --strict

ci: build audit lint vectors

clean:
	lake clean
