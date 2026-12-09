### A `semantics="duckdb"` verdict is DuckDB's own

- Under `semantics="duckdb"` the verdict, each postcondition and each key now
  come from the checker's verdict under DuckDB's own profile, which the run on
  DuckDB follows: it runs natively. Before, they came from the reference's
  proof, so a plan could be proved while DuckDB's run broke a postcondition:
  `AVG` of three 0.1s is 0.10000000000000002, above a proved `a <= 0.1`
  ([#3086](https://github.com/AlexanderNenninger/substrait-lean/issues/3086)).
- A postcondition that holds under the portable semantics and not under
  DuckDB's profile is unproved, with the reason `profile_open`, which names
  the options DuckDB leaves open. The report shows the portable verdict beside
  DuckDB's.
- Some verdicts that were proved are now unproved. Under `semantics="duckdb"`,
  22 of the catalogue's 54 proved plans are unproved, 13 of them TPC-H plans
  through `decimal_rescale`. 2 of the 25 proved tests of sverify-dbt's sample
  project are unproved, and dbt now runs them. One is the `primary_key`
  constraint of `customer_revenue_by_category`, so `sverify-dbt check` on the
  sample project exits 1 under its default `--fail-on contract`. Each of these holds on DuckDB
  too, but the checker does not prove it yet: it judges DuckDB's profile per
  plan, not per postcondition.
- sverify-dbt reads the same verdict, so a test it calls proved is one DuckDB's
  own run satisfies.
