{#- From Snowflake-Labs/dbt_constraints 1.0.10, macros/create_constraints.sql (Apache-2.0): its test definitions. -#}
{#- Define three tests for PK, UK, and FK that can be overridden by DB implementations.
    These tests have overloaded parameter names to be as flexible as possible. -#}

{%- test primary_key(model,
        column_name=none, column_names=[],
        quote_columns=false, constraint_name=none) -%}

    {%- if column_names|count == 0 and column_name -%}
        {%- do column_names.append(column_name) -%}
    {%- endif -%}

    {{ return(adapter.dispatch('test_primary_key', 'dbt_constraints')(model, column_names, quote_columns)) }}

{%- endtest -%}


{%- test unique_key(model,
        column_name=none, column_names=[],
        quote_columns=false, constraint_name=none) -%}

    {%- if column_names|count == 0 and column_name -%}
        {%- do column_names.append(column_name) -%}
    {%- endif -%}

    {{ return(adapter.dispatch('test_unique_key', 'dbt_constraints')(model, column_names, quote_columns)) }}

{%- endtest -%}


{%- test foreign_key(model,
        column_name=none, fk_column_name=none, fk_column_names=[],
        pk_table_name=none, to=none,
        pk_column_name=none, pk_column_names=[], field=none,
        quote_columns=false, constraint_name=none) -%}

    {%- if pk_column_names|count == 0 and (pk_column_name or field) -%}
        {%- do pk_column_names.append( (pk_column_name or field) ) -%}
    {%- endif -%}
    {%- if fk_column_names|count == 0 and (fk_column_name or column_name) -%}
        {%- do fk_column_names.append( (fk_column_name or column_name) ) -%}
    {%- endif -%}
    {%- set pk_table_name = pk_table_name or to -%}

    {{ return(adapter.dispatch('test_foreign_key', 'dbt_constraints')(model, fk_column_names, pk_table_name, pk_column_names, quote_columns)) }}

{%- endtest -%}
